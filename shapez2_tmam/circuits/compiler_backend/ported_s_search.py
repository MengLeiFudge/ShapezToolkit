"""组装四象限五层有线 S 枚举与候选筛选。"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path

from ...mari.blueprint import DIRECTIONS, _kind
from ..circuit import Literal, _TYPES, constant
from . import _write_blueprint
from .ported_closure_logic import _gate, _model
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_kg_support import _place, build as build_support
from .ported_replay import BatchReplay
from .ported_s_addition import build as build_addition
from .ported_s_bounds import _LANES, build_bounds
from .ported_s_counter import build_counter
from .ported_s_readout import build_readout

_ENUMERATOR = {'read': (0, 0), 'bounds': (7, 0), 'count': (1, 7), 'init': (13, 6)}
_FILTERED = {
    'support': (0, 0), 'addition': (16, 8), 'read': (11, 0), 'bounds': (18, 0), 'count': (12, 7), 'init': (24, 7),
}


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
    return orient((bp, report), 1)


def _parts(filtered):
    parts = {
        'bounds': build_bounds(), 'read': orient(build_readout(merge_counts=True), 2), 'count': build_counter(filtered),
        'init': _initial(),
    }
    if filtered:
        parts.update(addition=orient(build_addition(), 2), support=_support())
    return parts


def _connections(filtered):
    nets, published = {}, {}
    for z in range(5):
        sinks = [('read', f'target{z}'), ('bounds', f'row{z}')]
        if filtered:
            sinks.append(('addition', f'target{z}'))
            candidate = 'read', f'candidate{z}'
            nets[candidate] = [('addition', f'candidate{z}'), ('support', f'row{z}')]
            published[candidate] = candidate[1]
        if z < 4:
            sinks.append(('bounds', f'below{z+1}'))
        nets[None, f'target{z}'] = sinks
    for q in range(4):
        for name in ('lower', 'upper'):
            nets['bounds', f'{name}{q}'] = [('count', f'digit{q}_{name}')]
        nets['bounds', f'status{q}'] = [('init', f'status{q}')]
        count = 'count', f'count{q}'
        nets[count] = [('read', f'count{q}')]
        published[count] = count[1]
    nets['init', 'mode'] = [('count', 'initial')]
    if filtered:
        nets.update({('addition', 'accepted'): [('count', 'addition')], ('support', 'accepted'): [('count', 'support')],
                     (None, 'grounded'): [('support', 'grounded')]})
    return nets, published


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
    nets, published = _connections(filtered)
    bounds, blank_cost = ((0, 0, 26, 13), 4) if filtered else ((-1, -1, 16, 10), 8)
    blueprint, report = wire_in_place(components, nets, published, bounds, blank_cost=blank_cost)
    report['observe'] = {name.removeprefix('count_'): pin for name, pin in report['observe'].items()}
    if filtered:
        blueprint, report = trim_unused_wires(blueprint, report)
    clock = dict(phase_sequence=list(range(8)), pins=['p0', 'p1', 'p2', 'armed'], phase_ticks=300, reset_cycles=1)
    if filtered:
        depth, phase = _phase_ticks(blueprint, report)
        clock.update(phase_ticks=phase, feedback_depth=depth, minimum_margin=3 * phase - 8 * depth)
    report['clock'] = clock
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
