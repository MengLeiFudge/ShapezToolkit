"""以原位五行闭包和共享支撑扫描推进 Pin 候选。"""

import argparse
from pathlib import Path
from typing import cast

from . import _write_blueprint, ported_factory_closure, ported_factory_pin
from . import ported_pin_filter, ported_pin_sample, ported_pin_source, ported_support_hub
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _wire
from ._parallel import compute_scope, ordered_map
from .ported_auto_scan import _BITS
from .ported_closure_logic import _gate, _model
from .ported_factory_pin_proof import models
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import _end, _shift, orient
from .ported_leaf_recipe import _build_part
from .ported_pin_enum import _BANK, _place, _timing
from .ported_tail_workers import _edge_buses, build_s_work, link_s_scan

_PARAMETERS = ('mode', 'mask', *(f'member{q}' for q in range(4)))
_SOURCE = ('cap4', 'cap_valid', *(f'source{z}' for z in range(4)))
_POSITION = {'scan': (0, 0), 'control': (-8, -10), 'request': (8, -4),
             'certificate': (12, -4), 'returns': (18, -4)}
_ROWS = tuple(f'row{z}' for z in range(5))
_VERDICTS = ('chosen', 'exhausted')


def _clock(bp, report, cuts):
    clock = _timing(bp, report | {'observe': {name: report['observe'][name] for name in cuts}})
    ticks = cast(int, clock['phase_ticks'])
    if ticks > 3072:
        raise ValueError(f'Pin 调度需 {ticks} 刻/相，超过整厂主时钟')
    return clock


def wire(scan, control, *, target_entry=False, tail_edge=False, common_edge=False):
    """以共享支撑扫描真实回报推进顶盖枚举和正向复查。"""
    scan = orient(scan)
    control = orient(control, 1)
    interface = scan[1]
    interface['inputs']['scan_request'] = interface['inputs'].pop('filter_request')
    for field in ('ready', 'ok'):
        interface['outputs'][f'scan_{field}'] = interface['outputs'].pop(f'filter_{field}')
    parts = {'scan': scan}
    for boards in ordered_map(_build_part, models()):
        parts.update({name: orient(board) for name, (board, _) in boards.items()})
    _, paths = _graph(parts, {name for _, report in parts.values() for name in report['inputs']})
    nets = {src: dst for src, dst in paths.items() if src[0] is not None or len(dst) > 1}
    parts['control'] = control
    for name in _PARAMETERS:
        nets['control', name] = nets.pop((None, name), [('scan', name)])
    for name in ('replay', 'accepted'):
        nets['control', name] = [('request', name)]
    for name in ('closure_start', 'proof', 'skip_start'):
        nets['control', name] = [('certificate', name)]
    nets['control', 'filter_request'] = [('request', 'plan_request')]
    for part, fields in (('returns', ('filter_ready', 'filter_ok', 'replay_done', 'replay_ok')),
                         ('certificate', ('closure_chosen', 'closure_exhausted', 'proof_done', 'proof_ok'))):
        for name in fields:
            nets[part, name] = [('control', name)]
    for name in ('enable', 'armed', 'tuple_ready', 'p0', 'p1', 'p2', 'target4', *(f'col{q}' for q in range(4))):
        direct = ('scan', name) if name in interface['inputs'] else ('request', name)
        nets[None, name] = [*nets.get((None, name), (direct,)), ('control', name)]
    published = {('control', n): n for n in ('mode', 'mask', 'accepted', 'skip_start', 'closure_start', *_PARAMETERS[2:])}
    published.update({('scan', n): n for n in _SOURCE})
    placed = {name: (*part, _POSITION[name]) for name, part in parts.items()}
    first = tuple(sorted(nets, key=lambda src: src[0] is not None))
    if target_entry:
        # 外部五行从同一面进板，避免闭包合装后留下孤立的输入凹口。
        names = tuple(f'target{z}' for z in range(5))
        placed['target'] = (*orient(ported_pin_filter._side_lines(names), 2), (28, 1))
        for name in names:
            nets['target', name] = nets.pop((None, name), [('scan', name)])
        first = tuple(('target', name) for name in names) + tuple(src for src in first if src[1] not in names)
    bounds = (-26, -22, 64, 40)
    if common_edge:
        # 将顶盖调度和原来分散的回报口一并移到共享扫描的东侧。
        placed['control'] = (*control, (37, -14))
        inlets = (
            ('command', ('remaining_pins', 'proof_missed', 'enable'), (52, -10), 'control'),
            ('clock', _BITS, (52, -12), None),
            ('enum_state', ('tuple_ready', 'tuple_exhausted'), (55, -14), 'control'),
        )
        outlets = (
            ('reply', ('accepted', 'exhausted', 'fault', 'skip_start'), (52, -8), 'control'),
            ('cap', _PARAMETERS[1:], (52, -6), 'control'),
        )
        # 先在来源构造上方留出四列接缝，避免扇出时把入口落在内缝。
        columns = tuple(f'col{q}' for q in range(4))
        placed['col_entry'] = (*orient(ported_pin_filter._side_lines(columns), 1), (7, -4))
        for name in columns:
            nets['col_entry', name] = nets.pop((None, name))
        fields = ('closure_start', *_BITS)
        board, ports = orient(ported_pin_filter._side_lines(fields), 1)
        placed['closure_edge'] = board, ports, (4, 20)
        buses = _edge_buses(placed, nets, published, inlets=inlets, outlets=outlets)
        outputs = cast(dict[str, tuple[int, dict]], ports['outputs'])
        for name in _BITS:
            nets['clock', name].append(('closure_edge', name))
            outputs[f'closure_{name}'] = outputs.pop(name)
        nets['control', 'closure_start'].append(('closure_edge', 'closure_start'))
        published.pop(('control', 'closure_start'))
        first = (('control', 'closure_start'), *(('col_entry', name) for name in columns), *buses, *first)
        bounds = (-12, -21, 66, 28)
    elif tail_edge:
        # 尾控从西侧接余量与回溯命令，再从紧邻的板读 Pin 回报。
        commands = ('remaining_pins', 'proof_missed')
        results = ('accepted', 'exhausted', 'fault', 'skip_start')
        placed['commands'] = (*orient(ported_pin_filter._side_lines(commands)), (-9, -1))
        placed['results'] = (*orient(ported_pin_filter._side_lines(results), 2), (-9, 0))
        for name in commands:
            nets['commands', name] = nets.pop((None, name), [('control', name)])
        for name in results:
            nets.setdefault(('control', name), []).append(('results', name))
            published.pop(('control', name), None)
        first = (*(('commands', name) for name in commands), *(('control', name) for name in results), *first)
    bp, report = trim_unused_wires(*_wire(placed, nets, published, bounds, LeafFloor,
                                          blank_cost=1.5, route_attempts=96, retries=4, priority=first))
    cuts = tuple(f'{part}_{name}' for part, item in (('control', control), ('scan', scan))
                 for name in item[1]['feedback_cuts'])
    report.update(component='pin-scan-dispatch-wired', clock=_clock(bp, report, cuts), feedback_cuts=cuts)
    return bp, report


def close_dispatch(pin, closure, *, column_offset=0, tail_edge=False, common_edge=False):
    fields = (*_ROWS, 'closure_start')
    start = ported_pin_sample.build(fields, forward_clock=True)
    result = ported_pin_sample.build(_VERDICTS, local_clock=False)

    def valid(c, p):
        return {name: _gate(c, 'And', p[name], p['closure_start']) for name in _VERDICTS}

    gate = _place(_model(('closure_start', *_VERDICTS), valid), separate=False)
    pin = orient(pin)
    if tail_edge or common_edge:
        # 顶盖合法性已在调度件内消费，不占用尾控接口。
        ported_pin_filter._omit_ports(pin[0], pin[1]['outputs'], ('cap_valid',))
    parts = {'pin': (*pin, (0, 0)), 'sample': (*orient(start, 2), (5, 29)),
             'closure': (*orient(closure, 2), (6, 32)), 'gate': (*orient(gate, 2), (2, 39)),
             'result': (*orient(result, 2), (3, 31))}
    source = (*(f'source{z}' for z in range(4)), 'cap4', 'closure_start')
    nets: dict[tuple[str | None, str], list[tuple[str, str]]] = {
        ('pin', name): [('sample', field)] for name, field in zip(source, fields, strict=True)
    }
    nets.update({('sample', field): [('closure', field)] for field in _ROWS})
    # 只有模板启动闭包。采样请求同时标记可选顶盖与回报有效。
    nets['sample', 'closure_start'] = [('closure', 'optional_top'), ('gate', 'closure_start')]
    for origin, sink in (('closure', 'gate'), ('gate', 'result'), ('result', 'pin')):
        nets.update({(origin, name): [(sink, name)] for name in _VERDICTS})
    nets.update({(None, name): [('pin', name), ('sample', name)] for name in _BITS})
    nets.update({('sample', name): [('result', name)] for name in _BANK})
    published = {('pin', name): name for name in ('cap4', *source[:4], 'mode')}
    first = tuple(sorted(nets, key=lambda src: src[0] is not None))
    bounds, retries = (-40, -8, 64, 65), 4
    if column_offset or common_edge:
        for name, (bp, interface, (x, y)) in tuple(parts.items()):
            if name != 'pin':
                parts[name] = (bp, interface, (x + int(tail_edge or common_edge), y + column_offset + 6 * common_edge))
        if common_edge:
            # 西侧闭包沿用调度器内部四相分支，东侧相位口不再绕回。
            tile, side, *_ = _end(parts['sample'], 'inputs', 'armed')
            parts['local_clock'] = (*orient(ported_pin_filter._side_lines(_BITS), 2), _shift(tile, side))
            for name in _BITS:
                del nets[None, name]
                nets['pin', f'closure_{name}'] = [('local_clock', name)]
                nets['local_clock', name] = [('sample', name)]
            child = (*source[:4], 'cap4')
            parts['child_out'] = (*orient(ported_pin_filter._side_lines(child)), (53, 53))
            for name in child:
                nets['pin', name].append(('child_out', name))
                published.pop(('pin', name))
            replies = ('accepted', 'exhausted', 'fault', 'skip_start')
            parts['reply_out'] = (*orient(ported_pin_filter._side_lines(replies)), (81, 19))
            for name in replies:
                nets['pin', name] = [('reply_out', name)]
            commands = ('remaining_pins', 'proof_missed')
            parts['commands'] = (*orient(ported_pin_filter._side_lines(commands), 2), (81, 21))
            for name in commands:
                nets['commands', name] = [('pin', name)]
            first = (('pin', 'closure_start'), *(('commands', name) for name in commands),
                     *(('pin', name) for name in (*child, *replies)),
                     *(('pin', f'closure_{name}') for name in _BITS), ('sample', 'row2'))
            bounds, retries = (-12, -9, 104, 95), 6
        else:
            clock_position = (3, 27) if tail_edge else (1, 26)
            parts['clock'] = (*orient(ported_pin_filter._side_lines(_BITS)), clock_position)
            for name in _BITS:
                nets['clock', name] = nets.pop((None, name))
            first = (('sample', 'row2'), *(('clock', name) for name in _BITS))
            bounds, retries = (-40, -8, 86, 85), 10
    bp, report = trim_unused_wires(*_wire(parts, nets, published, bounds, LeafFloor,
                                          blank_cost=1.5, route_attempts=80, retries=retries, priority=first))
    cuts = tuple(f'pin_{name}' for name in pin[1]['feedback_cuts'])
    cuts += tuple(f'{part}_{name}' for part, item in (('sample', start), ('result', result))
                  for name in item[1]['observe'])
    report.update(component='factory-pin-closed-wired', clock=_clock(bp, report, cuts), feedback_cuts=cuts)
    return bp, report


def build_dispatch(*, with_s_work=False, tail_edge=False, node_edge=False, common_edge=False):
    """生成闭包前的 Pin 调度；东侧共边布局同时装入 S 运算区。"""
    filters = ported_pin_filter.build_with_source(ported_pin_source.build())
    scan = ported_pin_filter.link(ported_support_hub.build(sampled=True), filters, source_offset=7)
    with_s_work = with_s_work or common_edge
    dispatch = wire(scan, ported_factory_pin.build(), target_entry=with_s_work,
                    tail_edge=tail_edge, common_edge=common_edge)
    if with_s_work:
        return link_s_scan(dispatch, build_s_work(), feed_pin_target=True,
                           node_edge=node_edge, common_edge=common_edge)
    return dispatch


@compute_scope()
def build(*, with_s_work=False):
    dispatch = build_dispatch(with_s_work=with_s_work)
    bp, report = close_dispatch(dispatch, ported_factory_closure.build())
    if with_s_work:
        report.update(component='factory-pin-s-linked', support_scan_copies=1)
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成接入实际共享扫描与五行闭包的 Pin 调度件')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
