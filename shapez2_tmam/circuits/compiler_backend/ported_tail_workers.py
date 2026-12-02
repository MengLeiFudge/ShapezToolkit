"""组装四象限五层尾部搜索的共享支撑扫描与候选运算。"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
from typing import cast

from ...mari.blueprint import Wiring
from ..circuit import Circuit
from ..corner_program import CornerProgram
from . import _write_blueprint
from ._leaf_floor import LeafFloor
from ._leaf_layout import _wire
from .ported_auto_scan import _BITS
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_pin_enum import _timing as register_timing
from .ported_layout import Notch, _Netlist
from .ported_pin_filter import _side_lines
from .ported_pin_filter import build as build_pin_filter, hub_connections
from .ported_replay import BatchReplay
from .ported_s_addition import build as build_addition
from .ported_s_bounds import _LANES, build_bounds
from .ported_s_counter import _place, build_counter
from .ported_s_readout import build_readout
from .ported_s_search import _connections, _initial_logic
from .ported_support_hub import build as build_hub

_ROWS = range(5)
_PLACEMENT = {
    'filter': (0, 0, 0), 'hub': (1, 25, 5), 'addition': (2, 17, -3),
    'read': (2, 24, -4), 'bounds': (0, 31, -4), 'init': (2, 39, 2), 'count': (0, 27, 4),
}
_FLOOR = (0, -4, 42, 17)


def _initial_and_ready():
    c = Circuit()
    status = tuple(f'status{q}' for q in range(4))
    p = _inputs(c, (*status, 'enable', 'armed', 'p2', 'raw_ready', 'held_ready'))
    out = _initial_logic(c, {name: p[name] for name in status})
    n = CornerProgram(c)
    # A 组在前半轮稳定，后半轮保持最后一次发布值。
    sample = n.not_(p['p2'])
    active = n.and_(p['enable'], p['armed'])
    clear = n.or_(n.not_(active), n.and_(sample, n.not_(p['raw_ready'])))
    out['ready'] = n.or_(n.and_(active, sample, p['raw_ready']), n.and_(p['held_ready'], n.not_(clear)))
    out['held_ready'] = out['ready']
    model = _Netlist.from_circuit(c, p, out, feedback={'held_ready': 'held_ready'})
    model.feedback_nets = frozenset(model.live)
    ins = {name: (8 + q, 0) for q, name in enumerate(status)} | {
        name: Notch(8 + i, 2, 0, 'N') for i, name in enumerate(('enable', 'armed', 'p2', 'raw_ready'))}
    outs = {'mode': (8, 0), 'ready': Notch(9, 17, 0, 'S')}
    return _place((model, ins, outs), 2, _LANES[3], 2, 5, True)


def _parts():
    return {'filter': build_pin_filter(), 'hub': build_hub(), 'addition': build_addition(),
            'read': build_readout(merge_counts=True), 'bounds': build_bounds(),
            'init': _initial_and_ready(), 'count': build_counter(True, shared=True)}


def _networks(parts):
    nets, published = _connections(False)
    for z in _ROWS:
        sinks = nets.pop((None, f'target{z}'))
        nets[None, f'node_row{z}'] = [*sinks, ('addition', f'target{z}')]
        if 'hub' in parts:
            nets[None, f'node_row{z}'].append(('hub', f'preflight_row{z}'))
        candidate = 'read', f'candidate{z}'
        nets[candidate] = [('addition', f'candidate{z}')]
        if 'hub' in parts:
            nets[candidate].append(('hub', f's_row{z}'))
        published[candidate] = f's_candidate{z}'
    for q in range(4):
        published['count', f'count{q}'] = f's_count{q}'
    nets['addition', 'accepted'] = [('count', 'addition')]
    if 'hub' in parts:
        nets.update({('hub', 's_ok'): [('count', 'support')], ('hub', 's_ready'): [('count', 'support_ready')],
                     ('count', 's_req'): [('hub', 's_req')]})
    nets.update({('count', 's_ready'): [('init', 'raw_ready')],
                 (None, 's_enable'): [('count', 's_enable'), ('count', 'request_enable'), ('init', 'enable')],
                 (None, 'p2'): [('count', 'p2'), ('init', 'p2')],
                 (None, 'armed'): [('count', 'armed'), ('count', 'request_armed'), ('init', 'armed')]})
    if 'hub' in parts:
        nets.update(hub_connections())
    for module, name in nets:
        if module in ('hub', 'addition', 'filter', 'bounds', 'init') or (module, name) == ('count', 's_req'):
            report = parts[module][1]
            report.setdefault('observe', {})[name] = report['outputs'][name]
    return nets, published


def _rename(components):
    for part, side, names in (
        ('count', 'inputs', ('enable', 'advance')),
        ('count', 'outputs', ('ready', 'exhausted')),
        ('init', 'outputs', ('ready',)),
        ('bounds', 'inputs', tuple(f'bound{q}' for q in range(4))),
        ('filter', 'inputs', ('filter_request', 'mask', *(f'source{z}' for z in range(4)), *(f'target{z}' for z in _ROWS))),
        ('filter', 'outputs', ('filter_ready', 'filter_ok')),
    ):
        if part not in components:
            continue
        prefix = 'pin' if part == 'filter' else 's'
        pins = components[part][1][side]
        for name in names:
            pins[f'{prefix}_{name}'] = pins.pop(name)


def _timing(bp, report):
    replay = BatchReplay(bp, report)
    cut_names = tuple(f'count_register{q}' for q in range(4)) + tuple(
        f'count_state_register_{name}' for name in ('mode', 'ack', 'exhausted'))
    cuts = {replay.outputs[name] for name in cut_names}
    ports = {'preflight_ok': 'preflight_ok', 's_ok': 'hub_s_ok', 'pin_filter_ok': 'pin_filter_ok',
             'support_fault': 'support_fault', 'next_mode': 'count_state_next_mode'}
    roots = {name: replay.outputs[port] for name, port in ports.items()}
    dependencies = {}
    work = list(roots.values())
    while work:
        node = work.pop()
        if node not in dependencies:
            parents = set() if node in cuts else replay.dependencies[node]
            dependencies[node] = parents
            work.extend(parents - dependencies.keys())
    depths = {}
    for node in TopologicalSorter(dependencies).static_order():
        depths[node] = (node not in cuts) + max((depths[parent] for parent in dependencies[node]), default=0)
    measured = {name: depths[node] for name, node in roots.items()}
    feedback_depth = measured.pop('next_mode')
    phase_ticks = ((8 * feedback_depth + 128 + 29) // 30) * 10
    report.update(dependency_nodes=measured, feedback_cuts=cut_names, support_scan_copies=1,
                  clock=dict(phase_sequence=list(range(8)), pins=['p0', 'p1', 'p2', 'armed'], phase_ticks=phase_ticks,
                             feedback_depth=feedback_depth, minimum_margin=3 * phase_ticks - 8 * feedback_depth,
                             reset_cycles=1))
    return bp, report


def _assemble(pieces, placement, floor, *, blank_cost=1.0, route_first=()):
    parts = {name: (*orient(pair, placement[name][0]), placement[name][1:]) for name, pair in pieces.items()}
    _rename(parts)
    nets, published = _networks(parts)
    bp, report = wire_in_place(parts, nets, published, floor, blank_cost=blank_cost, route_attempts=96,
                               route_first=route_first)
    bp, report = trim_unused_wires(bp, report)
    report['component'] = 'tail-search-workers-wired'
    return _timing(bp, report)


def build():
    """生成单份共享支撑扫描的统一尾部搜索运算区。"""
    # 先留枢纽的 Pin 往返接缝，再接计数器北侧的相位与上下界。
    first = (
        *hub_connections(),
        *((None, name) for name in ('p0', 'p1', 'p2', 'armed', 's_enable', 's_advance')),
        *(('bounds', f'status{q}') for q in range(4)),
        *(('bounds', f'{end}{q}') for q in (2, 3, 1, 0) for end in ('upper', 'lower')),
        *(('count', f'count{q}') for q in (1, 2, 0, 3)),
        ('count', 's_ready'),
    )
    return _assemble(_parts(), _PLACEMENT, _FLOOR, blank_cost=1.2, route_first=first)


def _s_registers(bp, report):
    # 端口可能在跨板分支上。切在 A 组保持、装载和复位三个驱动汇合处。
    wiring = Wiring(bp['BP'])
    replay = BatchReplay(bp, report)
    offset = len(wiring.entries)
    registers = (
        *(f'count_register{q}' for q in range(4)),
        *(f'count_state_register_{name}' for name in ('mode', 'ack')),
        'count_end_register_end',
    )
    cuts = {}
    for name in registers:
        node = replay.outputs[name]
        while len(replay.dependencies[node]) == 1:
            (node,) = replay.dependencies[node]
        if node < offset or len(replay.dependencies[node]) != 3:
            raise ValueError(f'S 寄存器 {name} 未接到 A 组汇合线')
        net = node - offset
        index = next(i for i, (_, _, wires) in wiring.pins.items() if any(wiring._find(pin) == net for pin in wires))
        cuts[f'{name}_hold'] = wiring.entries[index]
    return cuts


def build_s_work():
    """导出只负责 S 枚举和追加许可的运算区，支撑扫描经外口接入。"""
    pieces = {'addition': build_addition(), 'read': build_readout(merge_counts=True), 'bounds': build_bounds(),
              'init': _initial_and_ready(), 'count': build_counter(True, shared=True, synchronous=True)}
    parts = {name: (*orient(pair, _PLACEMENT[name][0]), _PLACEMENT[name][1:]) for name, pair in pieces.items()}
    _rename(parts)
    nets, published = _networks(parts)
    phase_first = tuple((None, name) for name in ('p0', 'p1', 'p2', 'armed', 's_enable'))
    bp, report = trim_unused_wires(*_wire(parts, nets, published, (13, -6, 44, 19), LeafFloor,
                                          blank_cost=2, route_attempts=64, retries=8, priority=phase_first))
    cuts = _s_registers(bp, report)
    report['observe'].update(cuts)
    report.update(component='tail-s-work-wired', feedback_cuts=tuple(cuts),
                  clock=register_timing(bp, report | {'observe': cuts}))
    return bp, report


def _edge_buses(parts, nets, published, *, inlets, outlets):
    """把跨区接口排成朝东的板缝，保留原信号的内部消费者。"""
    first = []
    for board, fields, xy, default_sink in inlets:
        parts[board] = (*orient(_side_lines(fields), 2), xy)
        for name in fields:
            source = (board, name)
            sinks = nets.pop((None, name), None)
            if sinks is None:
                if default_sink is None:
                    raise ValueError(f'东侧入口 {name} 缺少内部接线')
                sinks = [(default_sink, name)]
            nets[source] = sinks
            first.append(source)
    for board, fields, xy, producer in outlets:
        parts[board] = (*orient(_side_lines(fields)), xy)
        for name in fields:
            origin = (producer, name)
            nets.setdefault(origin, []).append((board, name))
            published.pop(origin, None)
            first.append(origin)
    return tuple(first)


def link_s_scan(pin, s_work, *, feed_pin_target=False, node_edge=False, common_edge=False):
    """将 S 与节点预检接在 Pin 的共享扫描器上，可从同一候选驱动 Pin。"""
    pin = orient(pin)
    s_turn, s_position = (0, (51, 21)) if common_edge else (2, (40, 3))
    parts = {'pin': (*pin, (0, 0)), 's': (*orient(s_work, s_turn), s_position)}
    nets: dict[tuple[str | None, str], list[tuple[str, str]]] = {
        ('s', 's_req'): [('pin', 's_req')], ('pin', 's_ready'): [('s', 'support_ready')],
        ('pin', 's_ok'): [('s', 'support')],
    }
    published = {('s', 's_ready'): 's_ready'}
    for z in _ROWS:
        candidate, row = f's_candidate{z}', f'node_row{z}'
        nets['s', candidate] = [('pin', f's_row{z}')]
        if feed_pin_target:
            nets['s', candidate].insert(0, ('pin', f'target{z}'))
        nets[None, row] = [('s', row), ('pin', f'preflight_row{z}')]
        published['s', candidate] = candidate
    nets.update({(None, name): [('pin', name), ('s', name)] for name in _BITS})
    priority = tuple(sorted(nets, key=lambda src: (src[1] != 'armed', src[0] is not None)))
    bounds = (-6, -17, 82, 64)
    if common_edge:
        # S 和共享扫描面对面，阶段回报走同一个东侧贴靠边。
        inlets = (
            ('node', tuple(f'node_row{z}' for z in _ROWS), (79, 30), None),
            ('commands', ('s_enable', 's_advance'), (79, 25), 's'),
            ('phase', _BITS, (79, 9), None),
            ('preflight', ('preflight_req',), (79, 12), 'pin'),
        )
        outlets = (
            ('verdict', ('preflight_ok', 'preflight_ready', 'support_fault'), (79, 15), 'pin'),
            ('candidate', tuple(f's_candidate{z}' for z in _ROWS), (79, 35), 's'),
            ('status', ('s_ready', 's_exhausted', *(f's_count{q}' for q in range(4))), (79, 21), 's'),
        )
        first = _edge_buses(parts, nets, published, inlets=inlets, outlets=outlets)
        # 材料解码从读出端另取一份五行，东侧总线留给帧存储。
        candidates = tuple(f's_candidate{z}' for z in _ROWS)
        decode, interface = orient(_side_lines(candidates), 3)
        parts['decode'] = decode, interface, (56, 18)
        ports = cast(dict[str, tuple[int, dict]], interface['outputs'])
        for z, name in enumerate(candidates):
            nets['s', name].append(('decode', name))
            ports[f'decode_row{z}'] = ports.pop(name)
        priority = (('s', 's_req'), ('pin', 's_ready'), ('pin', 's_ok'), *first)
        bounds = (-6, -10, 87, 58)
    elif node_edge:
        # 节点行和 S 步进从相对的板缝接入，各自保留独立通道。
        rows = tuple(f'node_row{z}' for z in _ROWS)
        commands = ('s_enable', 's_advance')
        parts['node'] = (*orient(_side_lines(rows)), (46, 28))
        parts['step'] = (*orient(_side_lines(commands), 2), (62, 14))
        for name in rows:
            nets['node', name] = nets.pop((None, name))
        for name in commands:
            nets['step', name] = nets.pop((None, name), [('s', name)])
        priority = (*(('node', name) for name in rows), *(('step', name) for name in commands),
                    *(src for src in priority if src[1] not in (*rows, *commands)))
    bp, report = trim_unused_wires(*_wire(parts, nets, published, bounds, LeafFloor,
                                          blank_cost=0.8, route_attempts=96, retries=6, priority=priority))
    cuts = tuple(f'{part}_{name}' for part in ('pin', 's') for name in parts[part][1]['feedback_cuts'])
    clock = register_timing(bp, report | {'observe': {name: report['observe'][name] for name in cuts}})
    ticks = cast(int, clock['phase_ticks'])
    if ticks > 3072:
        raise ValueError(f'S 与共享扫描联装需 {ticks} 刻/相，超过整厂主时钟')
    report.update(component='tail-s-shared-scan-linked', support_scan_copies=1, feedback_cuts=cuts, clock=clock)
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成统一有线尾部搜索运算区')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--s-work', action='store_true', help='仅导出外接共享扫描的 S 运算区')
    args = parser.parse_args()
    try:
        _write_blueprint(*(build_s_work() if args.s_work else build()), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
