"""组装四象限五层尾部搜索的共享支撑扫描与候选运算。"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path

from ..circuit import Circuit
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_layout import Notch, _Netlist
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
        nets[None, f'node_row{z}'] = [*sinks, ('addition', f'target{z}'), ('hub', f'preflight_row{z}')]
        candidate = 'read', f'candidate{z}'
        nets[candidate] = [('addition', f'candidate{z}'), ('hub', f's_row{z}')]
        published[candidate] = f's_candidate{z}'
    for q in range(4):
        published['count', f'count{q}'] = f's_count{q}'
    nets.update({('addition', 'accepted'): [('count', 'addition')], ('hub', 's_ok'): [('count', 'support')],
                 ('hub', 's_ready'): [('count', 'support_ready')], ('count', 's_req'): [('hub', 's_req')],
                 ('count', 's_ready'): [('init', 'raw_ready')],
                 (None, 's_enable'): [('count', 's_enable'), ('count', 'request_enable'), ('init', 'enable')],
                 (None, 'p2'): [('count', 'p2'), ('init', 'p2')],
                 (None, 'armed'): [('count', 'armed'), ('count', 'request_armed'), ('init', 'armed')]})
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


def main():
    parser = argparse.ArgumentParser(description='生成统一有线尾部搜索运算区')
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
