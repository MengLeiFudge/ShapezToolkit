"""用唯一工道网关接通根判定、尾搜索与两遍配方验证。"""

import argparse
from pathlib import Path

from . import _write_blueprint
from . import ported_factory_leaf, ported_factory_tail_search, ported_root_gateway, ported_success_path
from . import ported_pin_sample, ported_target_closure
from . import ported_leaf_packets as packet
from ._leaf_floor import LeafFloor
from ._leaf_layout import _wire
from ._parallel import compute_scope
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _gate
from .ported_factory_gateway import RX, TX, WORKCELL_TX, _channel_ports, _receivers, _transmitters
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import _end, _notch, _shift, orient
from .ported_leaf_two_pass import _load
from .ported_pin_enum import _ONE, _ZERO, _place, _timing
from .ported_pin_filter import _board, _omit_ports, _side_lines, _wire_corridor

_ROWS = range(5)
_HEIGHTS = tuple(f'h{q}' for q in range(4))
_LEAF_CHOICE = ('alternate', *_HEIGHTS, 'capture_leaf')
_FRAME_ROWS = tuple(f'parent_{kind}{z}' for kind in ('target', 'pushed') for z in _ROWS)
_LEAF_ROWS = (*(f'source{z}' for z in range(4)), 'cap4')
_SNAPSHOT_FIELDS = ('capture', 'chosen', 'optional_top', 'alternate', *_HEIGHTS,
                    *(f'row{z}' for z in _ROWS), *(f'word{q}' for q in range(4)))
_WORKCELL_INPUTS = (('address', 'request', 'ack'), ('reset', 'loaded', 'clean', 'feed_request'))
_WORKCELL_CONTROLS = {'clean': 'clean_confirmed', 'loaded': 'loaded', 'feed_request': 'feed_request'}
_WORKCELL_GROUPS = tuple(WORKCELL_TX[i:i+4] for i in range(0, len(WORKCELL_TX), 4))
_WORKCELL_REPORTS = {'run': 'factory_run', 'feed': 'enable_feed', 'tag': 'packet_tag',
                     'length': 'length', 'replay_result': 'replay_result', 'accepted': 'accepted'}


def _split_clock():
    inputs = {name: _notch(3, 8 + i, 0) for i, name in enumerate(_BITS)}
    outputs = {f'{branch}_{name}': _notch(side, 8 + i, 0)
               for branch, side in (('tail', 2), ('success', 1)) for i, name in enumerate(_BITS)}
    aliases = {name: name.split('_', 1)[1] for name in outputs}
    return _board(*_wire_corridor('Foundation_1x1', aliases, inputs, outputs))


def _dock_success_clock(placed, name, *, prefix=''):
    ports = {field: _end(placed['success'], 'inputs', f'{prefix}{field}') for field in _BITS}
    positions = {(tile, side) for tile, side, _, _ in ports.values()}
    if len(positions) != 1:
        raise ValueError('成功路径四相入口须在同一板缝')
    (tile, side), = positions
    inputs = {name: _notch((side + 1) % 4, axis, level) for name, (_, _, axis, level) in ports.items()}
    outputs = {name: _notch((side + 2) % 4, axis, level) for name, (_, _, axis, level) in ports.items()}
    dock = _board(*_wire_corridor('Foundation_1x1', dict(zip(ports, ports)), inputs, outputs))
    placed[name] = (*orient(dock), _shift(tile, side))


_CLOSURE = ('chosen', 'exhausted', 'alternate', *_HEIGHTS)


def _verdict(c, p):
    direct = p['direct']
    out = {
        'chosen': _gate(c, 'Or', direct, p['closed_chosen']),
        'exhausted': _gate(c, 'And', p['closed_exhausted'], _gate(c, 'Not', direct)),
        'alternate': _choose(c, direct, _ZERO, p['closed_alternate']),
        'grounded': _ONE,
        'closed_top': _ZERO,
        'start': _gate(c, 'And', p['snapshot_ready'], p['replay_start']),
    }
    out.update({h: _choose(c, direct, _ZERO, p[f'closed_{h}']) for h in _HEIGHTS})
    return out


def _connections():
    nets = {}

    def add(source, field, *sinks):
        nets.setdefault((source, field), []).extend(sinks)

    for name in _BITS:
        add('root', name, ('clock_split', name), ('entry_sample', name))
        add('clock_split', f'tail_{name}', ('clock_dock', name), ('leaf_rows', name), ('leaf_choice', name))
        add('clock_split', f'success_{name}', ('verify_clock', name), ('success_clock', name),
            ('order_sample', name), ('frame_sample', name))
        add('clock_dock', name, ('tail', name))
        add('success_clock', name, ('success', name))
        add('verify_clock', name, ('success', f'verify_{name}'))
    add('root', 'target', ('entry', 'target'), ('success', 'target'), ('leaf', 'root_target'))
    add('root', 'enable', ('tail', 'frame_hold'), ('success', 'hold'))
    add('root', 'root_tail_enable', ('tail', 'enable'))
    add('root', 'root_budget', ('tail', 'budget'))
    add('root', 'root_snapshot_ready', ('leaf', 'capture_root'))
    add('root', 'root_replay_start', ('verdict', 'replay_start'))
    add('verdict', 'start', ('order_sample', 'start'))
    add('root', 'root_replay_frame_count', ('order_sample', 'frame_count'))
    for field in ('start', 'frame_count'):
        add('order_sample', field, ('success', field))
    for z in _ROWS:
        name = f'row{z}'
        add('root', f'root_{name}', ('tail', f'root_{name}'))
        add('tail', _LEAF_ROWS[z], ('leaf_rows', _LEAF_ROWS[z]))
        add('leaf_rows', _LEAF_ROWS[z], ('leaf', f'tail_{name}'))
    for field in _FRAME_ROWS:
        add('tail', field, ('frame_sample', field))
        add('frame_sample', field, ('success', field))
    for field in ('accepted', *_CLOSURE):
        add('entry', field, ('entry_sample', field))
        name = 'direct' if field == 'accepted' else f'closed_{field}'
        add('entry_sample', field, ('verdict', name))
    for field in ('chosen', 'exhausted'):
        add('verdict', field, ('root', f'root_closure_{field}'))
    for field in ('alternate', *_HEIGHTS):
        add('verdict', field, ('leaf', f'root_{field}'))
    for field in _HEIGHTS:
        add('tail', field, ('leaf_choice', field))
        add('leaf_choice', field, ('leaf', f'tail_{field}'))
    add('tail', 'alternate', ('leaf_turn_dock', 'alternate'))
    add('leaf_turn_dock', 'alternate', ('leaf_choice', 'alternate'))
    add('leaf_choice', 'alternate', ('leaf', 'tail_alternate'))
    add('verdict', 'closed_top', ('entry', 'address'))
    add('verdict', 'grounded', ('tail', 's_grounded'))
    for field in ('solved', 'frame_count', 'exhausted', 'fault'):
        add('tail', field, ('root', f'root_tail_{field}'))
    # 尾控等待快照回执，因此可以把捕获门控与切向、高度一起采样再过长线。
    add('tail', 'capture_leaf', ('leaf_choice', 'capture_leaf'))
    add('leaf_choice', 'capture_leaf', ('leaf', 'tail_select'))
    add('tail', 'phase', ('root', 'gateway_tail_phase'))
    add('tail', 'depth', ('root', 'gateway_tail_depth'))
    add('tail', 'frame_valid', ('frame_sample', 'valid'))
    add('frame_sample', 'frame_valid', ('success', 'frame_valid'))
    add('success', 'snapshot_ready', ('tail', 'leaf_ready'), ('verdict', 'snapshot_ready'))
    add('success', 'read_depth', ('tail', 'replay_read'), ('frame_sample', 'replay_read'))
    add('success', 'finished', ('root', 'root_replay_ready'))
    add('success', 'fault', ('root', 'root_replay_fault'))
    for field in _SNAPSHOT_FIELDS:
        add('leaf', field, ('success', field))
    for i, group in enumerate(_WORKCELL_INPUTS):
        for field in group:
            name = _WORKCELL_CONTROLS.get(field, f'ext_{field}')
            add(f'workcell_rx{i}', field, ('success', name))
    for i, group in enumerate(_WORKCELL_GROUPS):
        for field in group:
            add('success', _WORKCELL_REPORTS.get(field, f'out_{field}'), (f'workcell{i}', field))
    return nets


def _dock_snapshot(placed, nets):
    # 保持快照器凹口原位，在相邻岛格上按相同横向坐标和层高直接配对。
    groups = {}
    for name in _SNAPSHOT_FIELDS:
        tile, side, axis, level = _end(placed['success'], 'inputs', name)
        if side != 2:
            raise ValueError(f'快照字段 {name} 未朝向西侧接缝')
        groups.setdefault(_shift(tile, side), {})[name] = (axis, level)
    for i, (tile, ports) in enumerate(groups.items()):
        label = f'snapshot_dock{i}'
        inputs = {name: _notch(2, axis, level) for name, (axis, level) in ports.items()}
        outputs = {name: _notch(0, axis, level) for name, (axis, level) in ports.items()}
        board = _board(*_wire_corridor('Foundation_1x1', dict(zip(ports, ports)), inputs, outputs))
        placed[label] = (*orient(board), tile)
        for name in ports:
            nets['leaf', name] = [(label, name)]
            nets[label, name] = [('success', name)]


def _wire_parts(parts, nets):
    for name, (bp, report) in parts.items():
        sources = {port for owner, port in nets if owner == name}
        sinks = {port for targets in nets.values() for owner, port in targets if owner == name}
        if sinks != report['inputs'].keys() or not sources <= report['outputs'].keys():
            raise ValueError(f'{name} 整厂接缝不符：输入 {sorted(sinks ^ report["inputs"].keys())}，'
                             f'输出 {sorted(sources - report["outputs"].keys())}')
        _omit_ports(bp, report['outputs'], tuple(sorted(report['outputs'].keys() - sources)))
    # 帧读口朝向尾图东边，网关靠近尾控的订单和根行入口。
    placement = {'tail': (0, 0, 0), 'success': (3, 122, 23), 'root': (0, 101, 4),
                 'leaf': (3, 107, 62), 'entry': (0, 124, -10), 'verdict': (0, 116, 16),
                 'entry_sample': (0, 132, 7),
                 'order_sample': (0, 176, 18), 'frame_sample': (3, 172, 31),
                 'clock_split': (0, 103, 9), 'clock_dock': (2, 84, 23),
                 'leaf_turn_dock': (0, 6, 65), 'leaf_choice': (0, 4, 66), 'leaf_rows': (0, 52, 55)}
    placement.update({f'workcell{i}': (1, 181, (29, 49, 55)[i]) for i in range(len(_WORKCELL_GROUPS))})
    placement.update({f'workcell_rx{i}': (0, 181, y) for i, y in enumerate((46, 53))})
    placed = {name: (*orient(piece, placement[name][0]), placement[name][1:]) for name, piece in parts.items()}
    _dock_snapshot(placed, nets)
    _dock_success_clock(placed, 'success_clock')
    _dock_success_clock(placed, 'verify_clock', prefix='verify_')
    bounds = (-5, -38, 184, 112)
    priority = (('leaf_rows', 'cap4'), ('tail', 'cap4'), ('root', 'root_row3'),
                ('root', 'root_tail_enable'), ('success', 'snapshot_ready'), ('success', 'read_depth'),
                *(('root', name) for name in ('p2', 'p1', 'p0', 'armed')),
                *(('clock_split', f'{b}_{name}') for b in ('tail', 'success') for name in _BITS),
                ('success', 'finished'), ('success', 'fault'),
                *(('root', f'root_row{z}') for z in (4, 2, 1, 0)),
                *(('leaf', field) for field in _SNAPSHOT_FIELDS),
                *(('tail', f'parent_{kind}{z}') for kind in ('target', 'pushed') for z in _ROWS),
                *(('tail', signal) for signal in (*_HEIGHTS, *_LEAF_ROWS[:-1], 'alternate', 'capture_leaf')))
    return trim_unused_wires(*_wire(placed, nets, {}, bounds, LeafFloor,
                                  blank_cost=-0.9, route_attempts=72, retries=5, priority=priority))


def assemble(root, entry, tail, leaf, success, *, retain_timing_failure=False):
    closure_inputs = tuple(f'closed_{field}' for field in _CLOSURE)
    verdict = _place(packet.part(('direct', *closure_inputs, 'snapshot_ready', 'replay_start'), _verdict), separate=False)
    turn_dock = _board(*_wire_corridor('Foundation_1x1', {'alternate': 'alternate'},
                                      {'alternate': _notch(3, 9, 0)}, {'alternate': _notch(2, 9, 0)}))
    sample, sample_report = ported_pin_sample.build(('accepted', *_CLOSURE))
    sample_report['feedback_cuts'] = tuple(sample_report['observe'])
    parts = {name: orient(piece) for name, piece in (('root', root), ('entry', entry),
             ('tail', tail), ('leaf', leaf), ('success', success), ('verdict', verdict),
             ('clock_split', _split_clock()), ('clock_dock', _side_lines(_BITS)),
             ('leaf_turn_dock', turn_dock), ('entry_sample', (sample, sample_report)))}
    parts.update({f'workcell{i}': orient(_transmitters(names)) for i, names in enumerate(_WORKCELL_GROUPS)})
    parts.update({f'workcell_rx{i}': orient(_receivers(names, first=False)) for i, names in enumerate(_WORKCELL_INPUTS)})
    for name, fields in (('order_sample', ('start', 'frame_count')),
                         ('frame_sample', ('valid', 'replay_read', *_FRAME_ROWS)),
                         ('leaf_choice', _LEAF_CHOICE), ('leaf_rows', _LEAF_ROWS)):
        board, ref = ported_pin_sample.build(fields, read_stamp=name == 'frame_sample')
        ref['feedback_cuts'] = tuple(ref['observe'])
        parts[name] = orient((board, ref))
    cuts = tuple(f'{name}_{cut}' for name, (_, report) in parts.items() for cut in report.get('feedback_cuts', ()))
    bp, report = _wire_parts(parts, _connections())
    channels, reference = _channel_ports(bp), _channel_ports(root[0])
    if (report['inputs'] or report['outputs']
            or channels['receivers'].keys() != reference['receivers'].keys() | set(RX.values())
            or channels['transmitters'].keys() != reference['transmitters'].keys() | set(TX.values())):
        raise ValueError('整厂边界与单一无线网关不符')
    clock = _timing(bp, report | {'observe': {name: report['observe'][name] for name in cuts}},
                    trace=True)
    phase_ticks = root[1]['timing']['phase_ticks']
    depth, required = clock['feedback_depth'], clock['phase_ticks']
    assert isinstance(depth, int) and isinstance(required, int)
    margin = 3 * phase_ticks - 8 * depth
    timing_pass = phase_ticks == 3072 and required <= phase_ticks and margin > 0 and not clock['local_feedback_flywires']
    if not timing_pass and not retain_timing_failure:
        raise ValueError(f'整厂需要 {required} 刻/相（{depth} 节点），主时钟 {phase_ticks} 刻/相，采样余量 {margin} 刻')
    report.update(component='factory-wired', clock=clock, timing=root[1]['timing'],
                  channels={'receivers': RX, 'transmitters': TX},
                  timing_pass=timing_pass, master_margin=margin, global_radio_endpoints=sum(map(len, channels.values())),
                  feedback_cuts=cuts, feedback_cut_min_nodes=32)
    return bp, report


@compute_scope()
def build(parts=None):
    if parts is not None:
        return assemble(*map(_load, parts))
    return assemble(ported_root_gateway.build(factory_ports=True), ported_target_closure.unify(),
                    ported_factory_tail_search.build(), ported_factory_leaf.build(),
                    ported_success_path.build(factory_edge=True))


def main():
    parser = argparse.ArgumentParser(description='导出共用有线时钟和无线工道网关的四象限五层整厂')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--parts', nargs=5, type=Path, metavar='BLUEPRINT',
                        help='按顺序复用根网关、直根入口、尾搜索、叶端接缝、成功路径及各自接口表')
    args = parser.parse_args()
    try:
        _write_blueprint(*build(args.parts), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
