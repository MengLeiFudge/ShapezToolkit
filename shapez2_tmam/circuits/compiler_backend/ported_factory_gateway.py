"""工道无线端口和共用的八相主时钟。"""

import argparse
from pathlib import Path

from ...mari.blueprint import Wiring, _kind
from ...mari.signals import decode_constant
from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from ..factory_assembly.interface import FIELDS, LOADED, OPERATOR_INPUTS, ORDER_INPUTS, PACKET_TAG, WRITE_RESET, WRITE_STATUS
from . import _write_blueprint
from .ported_auto_scan import CLOCK_CHANNEL, _BITS, _PHASE_TICKS, _Y, build_clock
from .ported_closure_logic import _eq, _gate, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_layout import Notch, _Netlist
from .ported_pin_enum import _ONE, _choice, _overlap_controls, _place
from .ported_tail_frame_store import _qualify_public

RX = {'target': ORDER_INPUTS['target'], 'enable': 1704673, 'feed_request': 1702851,
      **{name: WRITE_STATUS[name] for name in ('address', 'request', 'ack')},
      'reset': WRITE_RESET, 'loaded': LOADED, 'clean': OPERATOR_INPUTS['clean_confirmed']}
TX = {'status': 1705399, 'root_phase': 1704674, 'tail_phase': 1705301, 'tail_depth': 1705344,
      'run': OPERATOR_INPUTS['run'], 'feed': OPERATOR_INPUTS['enable_feed'],
      **{name: channel for name, channel in ORDER_INPUTS.items() if name != 'target'}, 'tag': PACKET_TAG, **FIELDS}
WORKCELL_TX = tuple(name for name in TX if name not in ('status', 'root_phase', 'tail_phase', 'tail_depth'))
WORKCELL_RX = tuple(name for name in RX if name not in ('target', 'enable'))
DEFAULT_DIVISOR = 64
_BANK = ('a_keep', 'a_load', 'b_keep', 'b_load')
_BAND = dict(zip((*_BANK, 'carry'), ((8, 0), (9, 0), (10, 0), (11, 0), (8, 1)), strict=True))


def _receivers(names, *, first):
    c = Circuit()
    out = {name: c.add('ControlledSignalReceiver', Literal(RX[name])) for name in names}
    pins: dict[str, Notch | tuple[int, int]] = {name: Notch(8+i, 2, 0, 'N') for i, name in enumerate(names)}
    if first:
        out['clock_enable'] = out['enable']
        pins['clock_enable'] = (10, 0)
    else:
        pins = {name: Notch(2, 8+i, 0, 'W') for i, name in enumerate(names)}
    return _place(_Netlist.from_circuit(c, {}, out), outputs=pins, control=True, aligned=True, stride=2, front=2)


def _transmitters(names):
    c = Circuit()
    p = _inputs(c, names)
    ins = {name: Notch(8+i, 17, 0, 'S') for i, name in enumerate(names)}
    return _place(_Netlist.from_circuit(c, p, {}, transmitters={TX[name]: p[name] for name in names}),
                  inputs=ins, control=True, aligned=True, stride=2, front=2)


def _strobes():
    def calculate(c, p):
        n = CornerProgram(c)
        return _overlap_controls(c, p | {'enable': n.const(1)})
    return _place(_model(_BITS, calculate), inputs=dict(zip(_BITS, ((y, 0) for y in _Y), strict=True)),
                  outputs={key: _BAND[key] for key in _BANK}, control=True, aligned=True, stride=2, front=2)


def _digit(*, first=False, last=False, output=None):
    c = Circuit()
    p = _inputs(c, (*_BANK, 'a_digit', 'b_digit') + (() if first else ('carry',)) + (('status',) if last else ()))
    n = CornerProgram(c)
    carry = p.get('carry', _ONE)
    value = _eq(c, p['a_digit'], _ONE)
    next_bit = p['carry'] if last else _gate(c, 'XOr', value, carry)
    a = _choice(c, ((p['a_digit'], p['a_keep']), (p['b_digit'], p['a_load'])))
    b = _choice(c, ((p['b_digit'], p['b_keep']), (next_bit, p['b_load'])))
    if last:
        # 首次计数回卷后保持启用，直到快时钟复位并撤销全部选通信号。
        active = n.or_(p['a_keep'], p['b_keep'])
        a = n.and_(active, n.or_(p['a_digit'], n.and_(p['a_load'], p['b_digit'])))
        b = n.and_(active, n.or_(p['b_digit'], n.and_(p['b_load'], p['carry'])))
    out = {'hold_a': a, 'hold_b': b}
    if output:
        out[output] = a if last else _eq(c, a, _ONE)
    if not last:
        out['carry'] = value if first else n.and_(value, p['carry'])
    transmitter = {TX['status']: p['status']} if last else None
    model = _Netlist.from_circuit(c, p, out, feedback={'a_digit': 'hold_a', 'b_digit': 'hold_b'},
                                  transmitters=transmitter)
    if not last:
        model.outputs.update({name: model.inputs[name] for name in _BANK})
    return model


def _divider(bit_count):
    names = tuple(f'digit{i}' for i in range(bit_count)) + ('armed',)
    parts = {'strobes': (*_strobes(), (3, 0))}
    nets = {('strobes', key): [(names[0], key)] for key in _BANK}
    for i, name in enumerate(names):
        first, last = i == 0, i == bit_count
        output = _BITS[i - bit_count + 3] if bit_count - 3 <= i <= bit_count else None
        inputs: dict[str, Notch | tuple[int, int]] = {key: point for key, point in _BAND.items()
                                                     if not (first and key == 'carry')}
        outputs: dict[str, Notch | tuple[int, int]] = {}
        if not last:
            outputs.update((key, pos) for key, pos in _BAND.items())
        if i == 2:
            outputs = {key: Notch(y, 17, level, 'S') for key, (y, level) in _BAND.items()}
        if i == 3:
            inputs = {key: Notch(19-y, 17, level, 'S') for key, (y, level) in _BAND.items()}
        if last:
            inputs['status'] = Notch(8, 2, 1, 'N')
        if output:
            outputs[output] = Notch(9, 2, 2, 'N')
        piece = _place(_digit(first=first, last=last, output=output), inputs=inputs, outputs=outputs,
                       control=True, separate=False, aligned=True, stride=2, front=3)
        location = (4+i, 0) if i < 3 else (9-i, 1)
        parts[name] = (*orient(piece, 0 if i < 3 else 2), location)
        if not last:
            for signal in _BAND:
                nets[name, signal] = [(names[i+1], signal)]
    return parts, nets


def _channel_ports(bp):
    wiring = Wiring(bp['BP'])
    ports = {'receivers': {}, 'transmitters': {}}
    for i, (board, entry) in enumerate(wiring.entries):
        kind = _kind(entry)
        if kind not in ('ControlledSignalReceiver', 'ControlledSignalTransmitter'):
            continue
        ((source, _),) = wiring._direct_sources(i, 0)
        channel = decode_constant(wiring.entries[source][1]['C'])
        if not isinstance(channel, int):
            raise ValueError('无线端点需要静态频道')
        side = ports['receivers' if kind.endswith('Receiver') else 'transmitters']
        if channel in side:
            raise ValueError(f'重复的无线端点 {channel}')
        side[channel] = board, {k: entry.get(k, 0) for k in ('X', 'Y', 'L', 'R')}
    return ports


def build(divisor=DEFAULT_DIVISOR, *, remote_workcell=False):
    """用 48 刻主相位的整轮驱动有线二进制计数器。"""
    if divisor not in (8, 16, 32, 64):
        raise ValueError('分频倍数须为 8、16、32 或 64')
    # 每 8 个快相位记一次，低位分频，高三位驱动整厂。
    bit_count = divisor.bit_length() - 1
    clock, clock_report = build_clock()
    parts, divider_wires = _divider(bit_count)
    parts['clock'] = (*orient((clock, clock_report)), (1, 0))
    receivers = {name: channel for name, channel in RX.items() if not remote_workcell or name not in WORKCELL_RX}
    receive_names = tuple(receivers)
    for i, start in enumerate(range(0, len(receive_names), 3)):
        parts[f'rx{i}'] = (*_receivers(receive_names[start:start+3], first=i == 0), (0, i))
    transmitters = {name: channel for name, channel in TX.items() if not remote_workcell or name not in WORKCELL_TX}
    commands = tuple(name for name in transmitters if name != 'status')
    for i, start in enumerate(range(0, len(commands), 4)):
        parts[f'tx{i}'] = (*_transmitters(commands[start:start+4]), (1 + i, 2))
    nets = {('rx0', 'clock_enable'): [('clock', 'enable')],
            **{('clock', name): [('strobes', name)] for name in _BITS}, **divider_wires}
    _qualify_public(parts, nets)
    bp, report = wire_in_place(parts, nets, {}, (-2, -2, 9, 6), blank_cost=2,
                               route_attempts=96, check_single_input=True)
    for side in ('inputs', 'outputs'):
        for name in tuple(report[side]):
            _, _, short = name.partition('_')
            report[side][short] = report[side].pop(name)
    bp, report = trim_unused_wires(bp, report)
    channels = _channel_ports(bp)
    internal = set(range(CLOCK_CHANNEL, CLOCK_CHANNEL+6))
    if (set(channels['receivers']) != internal | set(receivers.values())
            or set(channels['transmitters']) != internal | set(transmitters.values())):
        raise ValueError('网关无线频道与工道和时钟协议不一致')
    ticks = divisor * _PHASE_TICKS
    report.update(component='factory-gateway-clock-wired', channels={'receivers': receivers, 'transmitters': transmitters},
                  global_receivers=len(channels['receivers']), global_transmitters=len(channels['transmitters']),
                  timing=dict(phase_ticks=ticks, cycle_ticks=8*ticks, fast_phase_ticks=_PHASE_TICKS,
                              divisor=divisor, clock_channels=tuple(sorted(internal)), reset_cycles=1))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出工道网关与共享有线分频时钟')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--divisor', type=int, default=DEFAULT_DIVISOR)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(args.divisor), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
