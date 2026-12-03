"""按八相位时钟一次冻结叶端的闭包字段。"""

import argparse
from copy import deepcopy
from pathlib import Path

from ...mari.blueprint import Wiring

from ..circuit import Circuit
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_auto_scan import _BITS
from .ported_closure_logic import _eq, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_layout import Notch, _Netlist
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _overlap_controls, _place, _timing
from .ported_replay import BatchReplay
from .ported_s_counter import _bank
from .ported_tail_frame_store import _qualify_public

FIELDS = ('optional_top', 'alternate', *(f'h{q}' for q in range(4)),
          *(f'row{z}' for z in range(5)), *(f'word{q}' for q in range(4)))
_CLOCKS = {'a_keep': (8, 0), 'a_load': (9, 0), 'b_keep': (10, 0), 'b_load': (11, 0)}
_BUS = {name: _CLOCKS[name] for name in ('a_keep', 'a_load', 'b_keep')} | {'push': (11, 0), 'copy': (8, 1)}


def _clock():
    return _model((*_BITS, 'hold'), lambda c, p: _overlap_controls(c, p | {'enable': _eq(c, p['hold'], _ONE)}))


def _capture():
    c = Circuit()
    p = _inputs(c, (*_CLOCKS, 'capture', 'chosen', 'a_ready', 'b_ready'))
    n = CornerProgram(c)
    ready = _eq(c, p['a_ready'], _ONE)
    write = n.and_(_eq(c, p['capture'], _ONE), _eq(c, p['chosen'], _ONE), n.not_(ready))
    out = {'push': n.and_(write, p['b_load']), 'copy': n.and_(n.not_(write), p['b_load'])}
    links = {}
    _bank(c, p | {'reset': _ZERO}, out, links, 'ready', _NONE, n.or_(ready, write))
    out['snapshot_ready'] = _eq(c, out['held_ready'], _ONE)
    model = _Netlist.from_circuit(c, p, out, feedback=links)
    model.outputs.update({name: model.inputs[name] for name in _CLOCKS if name != 'b_load'})
    return model


def _bank_model(count, forward, *, separate_commit=None):
    c = Circuit()
    fields = tuple(f'f{i}' for i in range(count))
    qualified = ('field_copy', 'field_push')
    separate = qualified if separate_commit is not None else ()
    p = _inputs(c, (*_BUS, *separate, *fields, *(f'{bank}_{name}' for name in fields for bank in ('a', 'b'))))
    out, links = {}, {}
    for index, name in enumerate(fields):
        a, b = f'a_{name}', f'b_{name}'
        copy, push = qualified if index == separate_commit else ('copy', 'push')
        out[f'frozen_{name}'] = _choice(c, ((p[a], p['a_keep']), (p[b], p['a_load'])))
        out[f'pending_{name}'] = _choice(c, ((p[b], p['b_keep']), (p[a], p[copy]), (p[name], p[push])))
        links.update({a: f'frozen_{name}', b: f'pending_{name}'})
    out.update({f'out_{name}': out[f'frozen_{name}'] for name in fields})
    model = _Netlist.from_circuit(c, p, out, feedback=links)
    if forward:
        model.outputs.update({name: model.inputs[name] for name in _BUS})
    return model


def _data_board(count, forward):
    inputs: dict[str, tuple[int, int] | Notch] = dict(_BUS)
    outputs: dict[str, tuple[int, int] | Notch] = dict(_BUS) if forward else {}
    for i in range(count):
        inputs[f'f{i}'] = Notch(8 + i, 2, 0, 'N')
        outputs[f'out_f{i}'] = Notch(8 + i, 17, 0, 'S')
    return _place(_bank_model(count, forward), inputs=inputs, outputs=outputs,
                  control=True, separate=False, stride=1, front=2, aligned=True)


def register_observations(bp, report):
    """定位各冻结字段的原生 A/B 回授汇合线，包括 ready。"""
    wiring = Wiring(bp['BP'])
    replay = BatchReplay(bp, report)
    offset = len(wiring.entries)
    feedback = {node: group for group in replay.feedback_components for node in group}
    observations = {}
    for name in (*FIELDS, 'snapshot_ready'):
        (a,) = replay.dependencies[replay.outputs[name]]
        if name == 'snapshot_ready':
            (compare,) = replay.dependencies[a]
            (a,) = (node for node in replay.dependencies[compare] if node in feedback)
        (b,) = {node for driver in replay.dependencies[a] for node, _ in replay.nodes[driver][1][0]
                if node >= offset and node != a and node in feedback[a]}
        observations[f'a_{name}'] = a - offset
        observations[f'b_{name}'] = b - offset
    taps = {}
    pending = set(observations.values())
    for index, (_, _, wires) in wiring.pins.items():
        for pin in wires:
            net = wiring._find(pin)
            if net in pending:
                board, point = wiring.entries[index]
                taps[net] = board, {key: point.get(key, 0) for key in ('X', 'Y', 'L', 'R')}
                pending.remove(net)
        if not pending:
            break
    return {name: taps[net] for name, net in observations.items()}


def build():
    """导出同周期提交有效位及十五项数据的本地寄存器。"""
    groups = tuple(FIELDS[i:i + 3] for i in range(0, len(FIELDS), 3))
    clock = _place(_clock(), outputs=_CLOCKS)
    capture = _place(_capture(), inputs=_CLOCKS | {'capture': Notch(8, 2, 1, 'N'), 'chosen': Notch(9, 2, 1, 'N')},
                     outputs=_BUS | {'snapshot_ready': Notch(10, 2, 1, 'N')}, control=True, separate=False)
    regular = _data_board(3, True)
    end = _data_board(3, False)
    parts = {'clock': (*clock, (-2, 0)), 'capture': (*capture, (-1, 0))}
    wires = {('clock', name): [('capture', name)] for name in _CLOCKS}
    previous = 'capture'
    for i, fields in enumerate(groups):
        part = f'fields{i}'
        parts[part] = (*deepcopy(regular if i + 1 < len(groups) else end), (i, 0))
        for name in _BUS:
            wires[previous, name] = [(part, name)]
        previous = part
    _qualify_public(parts, wires)
    bp, report = wire_in_place(parts, wires, {}, (-2, 0, len(groups), 1), blank_cost=1, check_single_input=True)
    for part, names in (('clock', (*_BITS, 'hold')), ('capture', ('capture', 'chosen'))):
        for name in names:
            report['inputs'][name] = report['inputs'].pop(f'{part}_{name}')
    for i, fields in enumerate(groups):
        for j, name in enumerate(fields):
            report['inputs'][name] = report['inputs'].pop(f'fields{i}_f{j}')
            report['outputs'][name] = report['outputs'].pop(f'fields{i}_out_f{j}')
    report['outputs']['snapshot_ready'] = report['outputs'].pop('capture_snapshot_ready')
    bp, report = trim_unused_wires(bp, report)
    report['observe'].update(register_observations(bp, report))
    report.update(component='leaf-snapshot-wired', fields=FIELDS, clock=_timing(bp, report),
                  feedback_cuts=tuple(report['observe']),
                  capture={'hold': 1, 'capture': 1, 'chosen': 1, 'rearm': 'hold=0 or armed=0'})
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线叶端锁存')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        bp, report = build()
        _write_blueprint(bp, report, args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
