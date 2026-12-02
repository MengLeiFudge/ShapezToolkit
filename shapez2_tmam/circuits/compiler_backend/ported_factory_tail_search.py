"""合装整厂尾控、两槽父帧、Pin/S 运算区与同步回报。"""

import argparse
from pathlib import Path

from . import _write_blueprint, ported_factory_rows, ported_factory_tail, ported_pin_sample, ported_tail_control
from ._leaf_floor import LeafFloor
from ._leaf_layout import _wire
from ._parallel import compute_scope
from .ported_auto_scan import _BITS
from .ported_closure_logic import _gate, _model
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import _end, _notch, _shift, orient
from .ported_pin_enum import _place, _timing
from .ported_pin_filter import _board, _omit_ports, _wire_corridor

_ROWS = range(5)
_COLS = range(4)
_SCAN = ('preflight_ready', 'preflight_ok', 'sampled_req')
_CHILD = (*(f'source{z}' for z in _COLS), 'cap4')
_STATUS = ('s_ready', 's_exhausted', *(f's_count{q}' for q in _COLS), *(f's_candidate{z}' for z in _ROWS))


def _checked_preflight():
    def ready(c, p):
        active = _gate(c, 'And', p['preflight_req'], p['sampled_req'])
        return {field: _gate(c, 'And', p[field], active) for field in _SCAN[:2]}
    return _place(_model(('preflight_req', *_SCAN), ready), separate=False)


def _clock_split(pin):
    tile, side, *_ = _end(pin, 'inputs', _BITS[0])
    inputs = {name: _notch(side, *_end(pin, 'inputs', name)[2:]) for name in _BITS}
    outputs = {f'pin_{name}': _notch((side + 2) % 4, *_end(pin, 'inputs', name)[2:]) for name in _BITS}
    outputs.update({name: _notch(1, 8 + i, 2) for i, name in enumerate(_BITS)})
    aliases = {name: name.removeprefix('pin_') for name in outputs}
    return (*_board(*_wire_corridor('Foundation_1x1', aliases, inputs, outputs)), _shift(tile, side))


def _connections():
    nets = {('pin', 'skip_start'): [('ctrl', 'skip_start')]}
    for origin, port in (('accepted', 'pin_proof'), ('exhausted', 'pin_exhausted'), ('fault', 'pin_fault'),
                         ('support_fault', 'support_fault')):
        nets['pin', origin] = [('ctrl', port)]
    for name in ('mask', *(f'col{q}' for q in _COLS), *(f'member{q}' for q in _COLS)):
        nets['pin', name] = [('ctrl', name)]
    for origin, port in (('pin_enable', 'enable'), ('proof_missed', 'proof_missed'), ('remaining_pins', 'remaining_pins'),
                         ('s_enable', 's_enable'), ('s_advance', 's_advance')):
        nets['ctrl', origin] = [('pin', port)]
    for name in _STATUS:
        nets['pin', name] = [('s_sample', name)]
        nets['s_sample', name] = [('ctrl', name.replace('s_candidate', 'pushed_row'))]
    for name in _SCAN[:2]:
        nets['pin', name] = [('preflight', name)]
        nets['preflight_guard', name] = [('ctrl', name)]
    for name in _SCAN:
        nets['preflight', name] = [('preflight_guard', name)]
    nets['ctrl', 'preflight'] = [('pin', 'preflight_req'), ('preflight', 'sampled_req'), ('preflight_guard', 'preflight_req')]
    for z in _ROWS:
        name = f'node_row{z}'
        nets['ctrl', name] = [('rows', f'row{z}'), ('pin', name)]
        nets['pin', _CHILD[z]] = [('ctrl', f'child_row{z}')]
    for q in _COLS:
        nets['rows', f'bound{q}'] = [('pin', f's_bound{q}')]
    nets['rows', 'eligible'] = [('ctrl', 'node_eligible')]
    for name in _BITS:
        nets['clock', f'pin_{name}'] = [('pin', name)]
        nets['clock', name] = [(part, name) for part in ('ctrl', 'preflight', 's_sample')]
    return nets


def assemble(pin, ctrl, rows):
    """使用分边后的尾控组装完整尾部，保留成功路径的父帧读口。"""
    pin, ctrl, rows = orient(pin), orient(ctrl, 2), orient(rows, 2)
    diagnostics = ('save', 'down', 'restore', 'resumed', 'read_parent', 's_match', 'slots_match', 'cap_match', 'valid0', 'valid1')
    _omit_ports(ctrl[0], ctrl[1]['outputs'], tuple(n for n in diagnostics if n in ctrl[1]['outputs']))
    limits = ('eligible', *(f'bound{q}' for q in _COLS))
    _omit_ports(rows[0], rows[1]['outputs'], tuple(n for n in rows[1]['outputs'] if n not in limits))
    diagnostics = (*limits, *(f'candidate_h{q}' for q in _COLS), 'columns_ok', 'has_crystal', 'mode', 'plan', 'reject')
    _omit_ports(pin[0], pin[1]['outputs'], tuple(n for n in diagnostics if n in pin[1]['outputs']))
    parts = {'pin': (*pin, (0, 0)), 'ctrl': (*ctrl, (92, 22)), 'rows': (*rows, (87, 59)),
             's_sample': (*orient(ported_pin_sample.build(_STATUS)), (85, 39)),
             'preflight': (*orient(ported_pin_sample.build(_SCAN)), (84, 48)),
             'preflight_guard': (*orient(_checked_preflight()), (89, 51))}
    parts['clock'] = _clock_split(parts['pin'])
    public = {('pin', name): name for name in _CHILD}
    public.update({('ctrl', f'node_row{z}'): f'node_row{z}' for z in _ROWS})
    commands = ('remaining_pins', 'proof_missed', 'preflight')
    first = (*(('ctrl', n) for n in commands), *(('clock', n) for n in _BITS), *(('pin', n) for n in _CHILD),
             *(('ctrl', f'node_row{z}') for z in _ROWS), *(('pin', n) for n in _STATUS))
    bp, report = trim_unused_wires(*_wire(parts, _connections(), public, (-14, -10, 146, 102), LeafFloor,
                                          blank_cost=1, route_attempts=72, retries=10, priority=first))
    parent = {*(f'parent_{kind}{z}' for kind in ('target', 'pushed') for z in _ROWS), 'frame_valid', 'frame_count'}
    if not parent <= report['outputs'].keys() or 'replay_read' not in report['inputs']:
        raise ValueError('尾帧回放接口缺失')
    cuts = tuple(f'{p}_{n}' for p in ('pin', 'ctrl', 's_sample', 'preflight')
                 for n in (parts[p][1].get('feedback_cuts') or parts[p][1]['observe']))
    clock = _timing(bp, report | {'observe': {n: report['observe'][n] for n in cuts}})
    report.update(component='factory-tail-search-wired', clock=clock, feedback_cuts=cuts, feedback_cut_min_nodes=32)
    return bp, report


@compute_scope()
def build():
    return assemble(ported_factory_tail.build_pin_search(common_edge=True),
                    ported_tail_control.build(split_edges=True), ported_factory_rows.build())


def main():
    parser = argparse.ArgumentParser(description='导出整厂有线尾部搜索闭环')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
