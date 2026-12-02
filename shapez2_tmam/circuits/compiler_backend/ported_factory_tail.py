"""将尾部 S 候选、四列枚举和 Pin 证书闭合在同一平面。"""

import argparse
from pathlib import Path

from . import _write_blueprint, ported_factory_closure, ported_factory_pin_schedule
from . import ported_factory_rows, ported_pin_enum
from ._leaf_floor import LeafFloor
from ._leaf_layout import _wire
from ._parallel import compute_scope
from .ported_auto_scan import _BITS
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import _end, _notch, _shift, footprint, orient
from .ported_pin_filter import _board, _side_lines, _wire_corridor

_COLUMNS = range(4)
_ROWS = range(5)


def _column_edge(parts, nets, published, phases):
    for name, xy in (('enum', (5, -13)), ('rows', (53, -15))):
        board, interface, _ = parts[name]
        parts[name] = board, interface, xy
    parts['clock'] = (*orient(_side_lines(phases), 2), (82, 8))
    commands = ('remaining_pins', 'proof_missed', 'enable')
    xy, facing, *_ = _end(parts['tail'], 'inputs', 'enable')
    inputs = {name: _notch(3 if name == 'enable' else 0, 8 + i, 0) for i, name in enumerate(commands)}
    outputs = {name: _notch((facing + 2) % 4, *_end(parts['tail'], 'inputs', name)[2:]) for name in commands}
    relay = _board(*_wire_corridor('Foundation_1x1', {name: name for name in commands}, inputs, outputs))
    parts['commands'] = (*relay, _shift(xy, facing))
    # 只分走启停，保留同一板缝上的余量和回溯口。
    nets['clock', 'enable'].remove(('tail', 'enable'))
    nets['clock', 'enable'].append(('commands', 'enable'))
    for name in commands:
        nets['commands', name] = [('tail', name)]
    columns = tuple(f'col{q}' for q in _COLUMNS)
    parts['columns'] = (*orient(_side_lines(columns)), (69, -12))
    for name in columns:
        nets['enum', name].append(('columns', name))
        published.pop(('enum', name))
    return (*(('clock', name) for name in phases), *(('enum', name) for name in columns),
            *(('tail', f'decode_row{z}') for z in _ROWS))


def wire_columns(dispatch, enum, rows, *, tail_edge=False, common_edge=False):
    """从 S 候选五行提取 Pin 的材料字并接通枚举的握手。"""
    dispatch, enum, rows = orient(dispatch), orient(enum), orient(rows, 1)
    enum[1]['observe'].update(ported_pin_enum.column_register_sites(*enum))
    for q in _COLUMNS:
        outputs = rows[1]['outputs']
        outputs[f'candidate_h{q}'] = outputs.pop(f'h{q}')
    phases = (*_BITS, 'enable')
    x = int(tail_edge)
    parts = {'tail': (*dispatch, (0, 0)), 'enum': (*enum, (3 + x, -14)),
             'rows': (*rows, (23 + x, -13)), 'clock': (*orient(_side_lines(phases)), (13 + x, -4))}
    nets = {('tail', 'tuple_advance'): [('enum', 'advance')], ('enum', 'ready'): [('tail', 'tuple_ready')],
            ('enum', 'exhausted'): [('tail', 'tuple_exhausted')]}
    for q in _COLUMNS:
        nets['rows', f'word{q}'] = [('enum', f'word{q}')]
        nets['enum', f'col{q}'] = [('tail', f'col{q}')]
    prefix = 'decode_row' if common_edge else 's_candidate'
    for z in _ROWS:
        nets['tail', f'{prefix}{z}'] = [('rows', f'row{z}')]
    nets.update({('clock', name): [('enum', name), ('tail', name)] for name in phases})
    published = {('enum', f'col{q}'): f'col{q}' for q in _COLUMNS}
    priority = tuple(sorted(nets, key=lambda n: n[1] != 'armed'))
    bounds = (-22, -27, 88, 68)
    if common_edge:
        priority = (*_column_edge(parts, nets, published, phases), *priority)
        bounds = (-10, -24, 96, 60)
    else:
        published.update({('tail', f's_candidate{z}'): f's_candidate{z}' for z in _ROWS})
    bp, report = trim_unused_wires(*_wire(parts, nets, published, bounds, LeafFloor,
                                          blank_cost=0.8, route_attempts=68, retries=6 if tail_edge or common_edge else 3,
                                          priority=priority))
    cuts = tuple(f'tail_{name}' for name in dispatch[1]['feedback_cuts'])
    cuts += tuple(f'enum_{name}' for name in enum[1]['observe'])
    report.update(feedback_cuts=cuts, clock=ported_factory_pin_schedule._clock(bp, report, cuts))
    offset = -min(y for board in bp['BP']['Entries'] for _, y in footprint(board))
    return (bp, report), offset


def build_pin_dispatch(*, tail_edge=False, node_edge=False, common_edge=False):
    dispatch = ported_factory_pin_schedule.build_dispatch(with_s_work=True, tail_edge=tail_edge,
                                                         node_edge=node_edge, common_edge=common_edge)
    return wire_columns(dispatch, ported_pin_enum.build(synchronous=True), ported_factory_rows.build(),
                        tail_edge=tail_edge, common_edge=common_edge)


@compute_scope()
def build_pin_search(*, tail_edge=False, node_edge=False, common_edge=False):
    """导出接收当前节点和搜索命令的 Pin/S 运算区。"""
    tail_edge = tail_edge or node_edge
    pin, offset = build_pin_dispatch(tail_edge=tail_edge, node_edge=node_edge, common_edge=common_edge)
    closure = ported_factory_closure.build()
    bp, report = ported_factory_pin_schedule.close_dispatch(pin, closure, column_offset=offset,
                                                           tail_edge=tail_edge, common_edge=common_edge)
    if common_edge:
        report['component'] = 'factory-pin-search-common-edge'
    elif node_edge:
        report['component'] = 'factory-pin-search-node-edge'
    else:
        report['component'] = 'factory-pin-search-tail-edge' if tail_edge else 'factory-pin-search-wired'
    report['support_scan_copies'] = 1
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出已接四列枚举的有线 Pin 搜索区')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--tail-edge', action='store_true', help='从西侧引出尾控命令与 Pin 回报')
    parser.add_argument('--node-edge', action='store_true', help='从独立板缝接入节点五行和 S 步进')
    args = parser.parse_args()
    try:
        _write_blueprint(*build_pin_search(tail_edge=args.tail_edge, node_edge=args.node_edge), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
