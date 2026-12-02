"""合装叶端、两层父帧回放及共用的两遍验证器。"""

import argparse
from functools import partial
from pathlib import Path

from ...mari.blueprint import _kind
from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from . import ported_leaf_packets as packet
from ._leaf_clock import build_clock_strip
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _pack, _size, _wire
from ._parallel import compute_scope, ordered_map
from .ported_auto_scan import _BITS
from .ported_closure_logic import _eq, _gate
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import footprint, orient
from .ported_leaf_recipe import _build_part, _clock, _registers
from .ported_leaf_snapshot import FIELDS, register_observations
from .ported_leaf_two_pass import _APPROACH, _clock_tree, _load
from .ported_pin_enum import _ONE, _ZERO, _choice, _timing
from .ported_tail_frame_store import PUSHED_ROWS, TARGET_ROWS
from .ported_tail_frame_writer import CANDIDATES

_LEAF, _READ_LAST, _RUN_LAST, _READ_ROOT, _RUN_ROOT, _DONE = map(Literal, range(6))
_BUS = ('bus_reset', 'bus_address', 'bus_request', 'bus_ack')
_GROUPS = (CANDIDATES[:2], CANDIDATES[2:5], CANDIDATES[5:])


def _leaf_modes(c, p):
    n = CornerProgram(c)
    count, phase = p['frame_count'], p['phase']
    single, double = (_eq(c, count, Literal(i)) for i in (1, 2))
    has_frames = n.or_(single, double)
    valid = n.or_(has_frames, _eq(c, count, _ZERO))
    return {'two_frames': double, 'has_frames': has_frames,
            'leaf_run': n.and_(p['active'], valid, _eq(c, phase, _LEAF)),
            'method_done': n.and_(p['active'], _eq(c, phase, _DONE))}


def _frame_modes(c, p):
    n = CornerProgram(c)
    phase = p['phase']
    read_last, run_last, read_root, run_root = (_eq(c, phase, value) for value in
                                               (_READ_LAST, _RUN_LAST, _READ_ROOT, _RUN_ROOT))
    last = n.or_(read_last, run_last)
    reading, running = n.or_(read_last, read_root), n.or_(run_last, run_root)
    return {'reading': reading, 'running': running,
            'frame_run': n.and_(p['active'], running, _eq(c, p['frame_valid'], _ONE)),
            'read_depth': _gate(c, 'If', n.and_(last, p['two_frames']), n.or_(reading, running))}


def _advance(c, p):
    n = CornerProgram(c)
    leaf_done = n.and_(_eq(c, p['phase'], _LEAF), _eq(c, p['leaf_done'], _ONE))
    ready = n.and_(p['reading'], _eq(c, p['frame_valid'], _ONE), _eq(c, p['frame_done'], _ZERO))
    frame_done = n.and_(p['running'], _eq(c, p['frame_done'], _ONE))
    return {'advance': n.or_(leaf_done, ready, frame_done)}


def _next(c, p):
    n = CornerProgram(c)
    phase = p['phase']
    skip = n.or_(n.and_(_eq(c, phase, _LEAF), n.not_(p['has_frames'])),
                 n.and_(_eq(c, phase, _RUN_LAST), n.not_(p['two_frames'])))
    increment = packet.table(c, phase, (1, 2, 3, 4, 5, None))
    return {'next_phase': _choice(c, ((_DONE, n.and_(p['advance'], skip)),
              (increment, n.and_(p['advance'], n.not_(skip))), (phase, n.not_(p['advance']))))}


def _scheduler():
    specs = (
        ('leaf_modes', ('phase', 'active', 'frame_count'), _leaf_modes),
        ('frame_modes', ('phase', 'active', 'two_frames', 'frame_valid'), _frame_modes),
        ('advance', ('phase', 'reading', 'running', 'leaf_done', 'frame_done', 'frame_valid'), _advance),
        ('next', ('phase', 'advance', 'has_frames', 'two_frames'), _next),
    )
    models = tuple((name, packet.part(inputs, calculate)) for name, inputs, calculate in specs)
    parts = {name: orient(bp) for result in ordered_map(_build_part, models) for name, (bp, _) in result.items()}
    clock = packet.part((*_BITS, 'run', 'reset'), _clock)
    strip = build_clock_strip(clock, ((_registers(('phase',)), ('phase',)),), packet.CLOCKS)
    outputs = ('leaf_run', 'frame_run', 'read_depth', 'method_done')
    inputs = (*_BITS, 'frame_count', 'frame_valid', 'leaf_done', 'frame_done', 'run', 'reset')
    origins, nets = _graph(parts | {'clock': strip}, inputs)
    packed = {key: [end for end in targets if end[0] in parts] for key, targets in nets.items() if key[0] in parts}
    placed, bounds = _pack(parts, packed, 43)
    left = -_size(strip)[0] - 1
    placed['clock'] = *strip, (left, 0)
    bounds = left - 3, bounds[1], bounds[2], bounds[3]
    nets = {key: targets for key, targets in nets.items() if key[0] is not None or len(targets) > 1}
    published = {origins[name]: name for name in outputs if origins[name] in nets}
    return orient(trim_unused_wires(*_wire(placed, nets, published, bounds, LeafFloor, blank_cost=2,
                                           route_attempts=40, retries=8)))


def _mux_group(index):
    fields = _GROUPS[index]

    def select(c, p):
        return {field: _choice(c, ((p[f'leaf_{field}'], p['leaf_run']), (p[f'frame_{field}'], p['frame_run'])))
                for field in fields}

    inputs = ('leaf_run', 'frame_run', *(f'{side}_{field}' for field in fields for side in ('leaf', 'frame')))
    name = f'mux{index}'
    result = _build_part((name, packet.part(inputs, select)))
    if len(result) != 1:
        raise ValueError(f'{name} 未能合为一板')
    return orient(result[name][0])


def _nets(nodes, external):
    def end(signal, fallback):
        return f'{external.get(signal, fallback)}_{signal}'

    connections = {}

    def join(source, *targets):
        connections['core', source] = [('core', target) for target in targets]

    join('verify_method_run', end('path_run', 'schedule'))
    join('schedule_method_done', 'verify_method_done')
    join('gen_leaf_done', 'schedule_leaf_done')
    join('writer_frame_done', 'schedule_frame_done')
    for field in FIELDS:
        join(f'snapshot_{field}', f'gen_{field}')
    for signal in _BUS:
        target = 'reset' if signal == 'bus_reset' else signal
        if signal == 'bus_reset':
            join(f'verify_{signal}', end(target, 'gen'), end('writer_reset', 'writer'), end('path_reset', 'schedule'))
        else:
            join(f'verify_{signal}', end(target, 'gen'), f'writer_{target}')
    muxes = tuple(name for name in nodes if name.startswith('mux'))
    join('schedule_leaf_run', end('run', 'gen'), *(f'{name}_leaf_run' for name in muxes))
    join('schedule_frame_run', end('writer_run', 'writer'), *(f'{name}_frame_run' for name in muxes))
    for index, group in enumerate(_GROUPS):
        for field in group:
            join(f'gen_{field}', f'mux{index}_leaf_{field}')
            join(f'writer_{field}', f'mux{index}_frame_{field}')
            join(f'mux{index}_{field}', f'verify_{field}')
    return connections


def _report_ports(report, external):
    clock_ports = {f'{part}_{name}': name for name, part in external.items()}
    child_read = {f'writer_{before}': after for before, after in zip(
        (*TARGET_ROWS, *PUSHED_ROWS), (*(f'parent_target{z}' for z in range(5)),
                                      *(f'parent_pushed{z}' for z in range(5))), strict=True)}
    for side in ('inputs', 'outputs', 'observe'):
        ports = report[side]
        for name in tuple(ports):
            key: str = name.removeprefix('core_')
            if key in clock_ports:
                key = clock_ports[key]
            else:
                key = child_read.get(key, key).removeprefix('verify_').removeprefix('snapshot_').removeprefix('schedule_')
            if key != name:
                if key in ports:
                    raise ValueError(f'成功路径端口名称重复：{key}')
                ports[key] = ports.pop(name)


def _parts(snapshot, recipe, verifier, writer, *, factory_edge):
    paths = snapshot, recipe, verifier, writer
    if all(path is not None for path in paths):
        return tuple(map(_load, paths))
    if any(path is not None for path in paths):
        raise ValueError('复用蓝图时须同时指定锁存、叶端发生器、验证器和父帧写入器')
    from . import ported_leaf_recipe, ported_leaf_snapshot, ported_tail_frame_writer, ported_two_pass

    return tuple(map(orient, (ported_leaf_snapshot.build(), ported_leaf_recipe.build(),
                              ported_two_pass.build(leaf_ports=True, factory_ports=factory_edge),
                              ported_tail_frame_writer.build())))


@compute_scope()
def build(snapshot=None, recipe=None, verifier=None, writer=None, *, factory_edge=False):
    """以两槽读口从最深父帧回放到槽零，统一交给两遍验证器。"""
    snap, gen, verify, frame = _parts(snapshot, recipe, verifier, writer, factory_edge=factory_edge)
    if not snap[1].get('feedback_cuts'):
        snap[1]['observe'].update(register_observations(*snap))
    width, height = _size(gen)
    vw, vh = _size(verify)
    scheduler = _scheduler()
    right = max(width - 6, vw + 5)
    parts = {'gen': (*gen, (0, 0)), 'verify': (*verify, (4, height + 5)), 'snapshot': (*snap, (9, -4)),
             'writer': (*frame, (right + 1, height + 2)), 'schedule': (*scheduler, (right + 1, height + 15))}
    if factory_edge:
        # 把快照入口与父帧读口引到不同外沿。
        parts['snapshot'] = (*snap, (9, -9))
        parts['writer'] = (*frame, (right + 3, height + 2))
    for index, (x, y) in enumerate(((12, height + 2), (1, height + 3), (18, height + 2))):
        parts[f'mux{index}'] = (*_mux_group(index), (x, y))
    controls = {'writer': (('run', 'writer_run', 1), ('reset', 'writer_reset', 3)),
                'schedule': (('run', 'path_run', 1), ('reset', 'path_reset', 3))}
    (bp, report), external = _clock_tree(parts, controls, factory_edge=factory_edge)
    nets = _nets(parts, external)
    bounds = -12, -12, right + max(_size(frame)[0], _size(scheduler)[0]) + 12, height + vh + 28
    if factory_edge:
        bounds = bounds[0], bounds[1], bounds[2] + 5, bounds[3]
    floor, priority, published = LeafFloor, _APPROACH, {}
    if factory_edge:
        parents = tuple(f'writer_{name}' for name in (*TARGET_ROWS, *PUSHED_ROWS))
        gateway = ('verify_accepted', 'verify_length', 'verify_replay_result', 'verify_packet_tag')
        entries = {(None, name): [('core', name)] for name in parents}
        published = {('core', name): name for name in gateway}
        nets.update(entries)
        nets.update(dict.fromkeys(published, ()))
        priority = (*entries, *published, *_APPROACH)
        faces = dict.fromkeys(parents, 3) | dict.fromkeys(gateway, 0)
        floor = partial(LeafFloor, faces=faces, prefer_edge=False)
    blueprint, result = _wire({'core': (bp, report, (0, 0))}, nets, published, bounds, floor,
                              blank_cost=-0.75, route_attempts=36, retries=8, priority=priority)
    _report_ports(result, external)
    platforms = blueprint['BP']['Entries']
    # 原组件和新时钟树都可能含纯布线板，按成图器件辨认。
    corridors = [i for i, platform in enumerate(platforms)
                 if all(_kind(entry).startswith('Wire') for entry in platform['B']['Entries'])]
    result.update(corridor_boards=corridors, corridor_tiles=sum(len(footprint(platforms[i])) for i in corridors))
    result.update(component='success-path-wired', maximum_parent_frames=2, frame_read_order='deepest first',
                  feedback_cuts=list(result['observe']), clock=_timing(blueprint, result))
    if result['clock']['phase_ticks'] > 3072:
        raise ValueError(f"成功路径需要 {result['clock']['phase_ticks']} 刻/相，超过整厂主时钟预算")
    return blueprint, result


def main():
    parser = argparse.ArgumentParser(description='导出两遍验证的有线成功路径')
    for name in ('snapshot', 'recipe', 'verifier', 'writer'):
        parser.add_argument(f'--{name}', type=Path)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(args.snapshot, args.recipe, args.verifier, args.writer), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
