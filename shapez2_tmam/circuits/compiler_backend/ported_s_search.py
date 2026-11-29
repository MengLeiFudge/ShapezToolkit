"""组装四象限五层有线 S 枚举与候选筛选。"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path

from ...mari.blueprint import DIRECTIONS, _kind
from ..circuit import Literal, _TYPES, constant
from . import _write_blueprint
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _gate, _model
from .ported_floor_wires import orient, wire_floor
from .ported_kg_support import _place, build as build_support
from .ported_layout import Notch
from .ported_replay import BatchReplay
from .ported_s_addition import build as build_addition
from .ported_s_bounds import _LANES, build_bounds
from .ported_s_counter import build_counter
from .ported_s_readout import build_readout

_ENUMERATOR = {
    'bounds': (0, 0), 'read': (-7, 1), 'count': (-5, 8), 'target': (-2, -1), 'init': (6, 10), 'emit': (7, 11),
}
_FILTERED = {
    'bounds': (0, 0), 'read': (-7, 1), 'count': (-5, 9), 'target': (-1, -1), 'init': (6, 7), 'emit': (7, 11),
    'addition': (-13, -1), 'support': (-19, 8), 'ground': (-15, 7), 'emit_rows': (-10, 5),
}
_ENUMERATOR_ORDER = '''bounds.status0 target.target2 bounds.lower1 count.count2 bounds.status2 target.target3
bounds.upper2 bounds.lower0 bounds.upper1 bounds.lower3 target.target1 count.count1 target.target0 bounds.upper3
bounds.status3 target.target4 bounds.lower2 bounds.upper0 count.count3 bounds.status1 count.count0 init.mode'''
_FILTERED_ORDER = '''bounds.lower1 bounds.upper3 read.candidate3 addition.accepted bounds.lower0
 target.target2 init.mode target.target0 count.count1 bounds.lower3 bounds.upper2 bounds.status3 count.count3
 target.target3 read.candidate2 count.count2 read.candidate1 bounds.upper1 ground.grounded bounds.upper0
 bounds.status1 bounds.lower2 bounds.status0 read.candidate0 read.candidate4 count.count0 bounds.status2 target.target4
 support.accepted target.target1'''


def _ports(names):
    inputs = {name: Notch(8 + i % 4, 2, i // 4, 'N') for i, name in enumerate(names)}
    outputs = {name: Notch(p.x, 17, p.level, 'S') for name, p in inputs.items()}
    bp, report = _wire_corridor('Foundation_1x1', {name: name for name in names}, inputs, outputs)
    ports = {side: {name: (0, port) for name, port in report[side].items()} for side in ('inputs', 'outputs')}
    return bp, dict(ports, corridor_boards=[0])


def _initial():
    names = tuple(f'status{q}' for q in range(4))

    def make(c, p):
        def all_of(values):
            a, b, d, e = values
            return _gate(c, 'And', _gate(c, 'And', a, b), _gate(c, 'And', d, e))

        valid = all_of(c.add('LogicGateCompare', value, Literal(None), config='Bg==') for value in p.values())
        zero = all_of(p.values())
        branches = (_gate(c, 'If', Literal(3), _gate(c, 'Not', valid)),
                    _gate(c, 'If', Literal(2), zero),
                    _gate(c, 'If', Literal(0), _gate(c, 'And', valid, _gate(c, 'Not', zero))))
        c.aliases.append(branches)
        return {'mode': branches[0]}

    model = _model(names, make)
    model.lane_nets = ()
    return _place(model, {name: (8 + q, 0) for q, name in enumerate(names)}, {'mode': (8, 0)},
                  stride=2, front=2, lanes=_LANES[1], aligned=False)


def _support():
    bp, report = orient(build_support(), 1)
    board, pad = report['inputs'].pop('optional_top')
    entries = bp['BP']['Entries'][board]['B']['Entries']
    dx, dy = DIRECTIONS[pad['R']]
    site = pad['X'], pad['Y'], pad['L']
    inner = site[0] + dx, site[1] + dy, site[2]
    for i, item in enumerate(entries):
        if (item['X'], item['Y'], item.get('L', 0)) == inner and _kind(item) == 'WireForward':
            entries[i] = dict(item, T=_TYPES['ConstantSignal'], R=pad['R'], C=constant(0))
            break
    else:
        raise ValueError('可选顶层凹口内侧需要直线才能固化信号')
    entries[:] = [item for item in entries if (item['X'], item['Y'], item.get('L', 0)) != site]
    for n in range(5):
        index, port = report['outputs'].pop(f'reached_row{n}')
        payload = bp['BP']['Entries'][index]['B']['Entries']
        payload[:] = [item for item in payload if any(item.get(k, 0) != port[k] for k in ('X', 'Y', 'L'))]
    return bp, report


def _parts(filtered):
    parts = {
        'bounds': build_bounds(), 'read': orient(build_readout(merge_counts=True), 2), 'count': build_counter(filtered),
        'target': _ports(tuple(f'target{z}' for z in range(5))), 'init': _initial(),
        'emit': _ports(tuple(f'count{q}' for q in range(4))),
    }
    if filtered:
        parts.update(addition=orient(build_addition(), 2), support=_support(),
                     ground=_ports(('grounded',)), emit_rows=_ports(tuple(f'candidate{z}' for z in range(5))))
    return parts


def _connections(filtered):
    nets = {}
    for z in range(5):
        sinks = [('read', f'target{z}'), ('bounds', f'row{z}')]
        if filtered:
            sinks.append(('addition', f'target{z}'))
            nets['read', f'candidate{z}'] = [('addition', f'candidate{z}'), ('support', f'row{z}'),
                                             ('emit_rows', f'candidate{z}')]
        if z < 4:
            sinks.append(('bounds', f'below{z+1}'))
        nets['target', f'target{z}'] = sinks
    for q in range(4):
        for name in ('lower', 'upper'):
            nets['bounds', f'{name}{q}'] = [('count', f'digit{q}_{name}')]
        nets['bounds', f'status{q}'] = [('init', f'status{q}')]
        nets['count', f'count{q}'] = [('read', f'count{q}'), ('emit', f'count{q}')]
    nets['init', 'mode'] = [('count', 'initial')]
    if filtered:
        nets.update({('addition', 'accepted'): [('count', 'addition')], ('support', 'accepted'): [('count', 'support')],
                     ('ground', 'grounded'): [('support', 'grounded')]})
    return nets


def _phase_ticks(blueprint, report):
    replay = BatchReplay(blueprint, report)
    cuts = {replay.outputs[f'register{q}'] for q in range(4)}
    roots = [replay.outputs[f'sampled_{name}'] for name in ('addition', 'support')]
    dependencies = {}
    work = roots.copy()
    while work:
        node = work.pop()
        if node not in dependencies:
            parents = set() if node in cuts else replay.dependencies[node]
            dependencies[node] = parents
            work.extend(parents - dependencies.keys())
    depth = {}
    for node in TopologicalSorter(dependencies).static_order():
        depth[node] = (node not in cuts) + max((depth[p] for p in dependencies[node]), default=0)
    # 从 A 写回到下一次采样至少有三个整相，按每节点八刻预留传播窗。
    selector_depth = max(depth[root] for root in roots) + 2
    phase = ((8 * selector_depth + 128 + 29) // 30) * 10
    return selector_depth, phase


def build(*, filtered=False):
    """生成原生蓝图与端口、相长表。两件均通过有线凹口接外部时钟。"""
    parts = _parts(filtered)
    if filtered:
        for name in ('addition', 'support'):
            parts[name][1]['observe'] = {f'{name}_accepted': parts[name][1]['outputs']['accepted']}
    positions = _FILTERED if filtered else _ENUMERATOR
    components = {name: (*part, positions[name]) for name, part in parts.items()}
    nets = _connections(filtered)
    order = [tuple(key.split('.')) for key in (_FILTERED_ORDER if filtered else _ENUMERATOR_ORDER).split()]
    bounds, reuse, capacity = ((-32, -17, 16, 26), 12, 11) if filtered else ((-11, -4, 16, 14), 8, 12)
    blueprint, report = wire_floor(components, {k: nets[k] for k in order}, bounds, reuse_weight=reuse, capacity=capacity)
    base = 0
    report['components'] = {}
    for name, (part, port_table) in parts.items():
        stop = base + len(part['BP']['Entries'])
        report['components'][name] = list(range(base, stop))
        report['corridor_boards'].extend(base + board for board in port_table.get('corridor_boards', ()))
        base = stop
    report['corridor_boards'].sort()
    report['inputs'] = {name.split('_', 1)[1]: port for name, port in report['inputs'].items()}
    report['outputs'] = {name.rsplit('_', 1)[1]: port for name, port in report['outputs'].items()}
    report['observe'] = {name.removeprefix('count_'): port for name, port in report['observe'].items()}
    report['clock'] = {'phase_sequence': list(range(8)), 'pins': ['p0', 'p1', 'p2', 'armed'], 'phase_ticks': 300,
                       'reset_cycles': 1}
    if filtered:
        depth, phase = _phase_ticks(blueprint, report)
        report['clock'].update(phase_ticks=phase, feedback_depth=depth, minimum_margin=3 * phase - 8 * depth)
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线 S 前态搜索蓝图')
    parser.add_argument('--filtered', action='store_true', help='加上 S 追加许可和 K/G 支撑筛选')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(filtered=args.filtered), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
