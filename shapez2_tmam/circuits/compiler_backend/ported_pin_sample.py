"""按整厂八相位时钟同步采样一组有线信号。"""

from copy import deepcopy

from .ported_auto_scan import _BITS
from .ported_closure_logic import _model
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_layout import Notch
from .ported_pin_enum import _BANK, _overlap_controls, _place, _register
from .ported_tail_frame_store import _hide_observed_ports

_CLOCK = {name: (8 + i, 0) for i, name in enumerate(_BANK)}


def _bank(size, forward, *, read_stamp=False):
    fields = tuple(f'f{i}' for i in range(size))
    model = _register(fields, read_stamp=read_stamp)
    inputs = {name: Notch(8 + i, 2, 0, 'N') for i, name in enumerate(fields)}
    outputs: dict[str, tuple[int, int] | Notch] = {
        name: Notch(8 + i, 17, 0, 'S') for i, name in enumerate(fields)
    }
    if read_stamp:
        outputs['frame_valid'] = Notch(11, 17, 0, 'S')
    inputs = {f'data_{name}': pin for name, pin in inputs.items()} | _CLOCK
    if forward:
        model.outputs.update({name: model.inputs[name] for name in _BANK})
        outputs.update(_CLOCK)
    return _place(model, inputs=inputs, outputs=outputs, control=True, separate=False, stride=1, aligned=True)


def build(fields, *, local_clock=True, forward_clock=False, read_stamp=False):
    """第 2～3 相采样整组输入，第 5～6 相提交至 A 组。"""
    fields = tuple(fields)
    if read_stamp and fields[:2] != ('valid', 'replay_read'):
        raise ValueError('父帧采样先接有效位和读址')
    groups = tuple(fields[i:i + 3] for i in range(0, len(fields), 3))
    parts, nets = {}, {}
    if local_clock:
        clock = _model(_BITS, lambda c, p: _overlap_controls(c, p | {'enable': p['armed']}))
        parts['clock'] = (*_place(clock, outputs=_CLOCK, separate=False), (0, 0))
    for i, names in enumerate(groups):
        name = f'bank{i}'
        stamp_bank = read_stamp and i == 0
        board, ports = deepcopy(_bank(len(names), forward_clock or i + 1 < len(groups), read_stamp=stamp_bank))
        stamp_out = {'frame_valid': ports['outputs']['frame_valid']} if stamp_bank else {}
        ports['inputs'] = {**{field: ports['inputs'][f'data_f{j}'] for j, field in enumerate(names)},
                           **{pin: ports['inputs'][pin] for pin in _BANK}}
        ports['outputs'] = {**{field: ports['outputs'][f'f{j}'] for j, field in enumerate(names)},
                            **{pin: ports['outputs'][pin] for pin in _BANK if pin in ports['outputs']}, **stamp_out}
        ports['observe'] = {field: ports['outputs'][field] for field in names}
        parts[name] = board, ports, (i + int(local_clock), 0)
        if i or local_clock:
            before = f'bank{i - 1}' if i else 'clock'
            for pin in _BANK:
                nets[before, pin] = [(name, pin)]
    bp, report = wire_in_place(parts, nets, {}, (0, 0, len(parts), 1), blank_cost=1, existing_docks=True)
    if read_stamp:
        _hide_observed_ports(bp, report, {name: f'bank0_{name}' for name in ('valid', 'replay_read')})
        bp, report = trim_unused_wires(bp, report)
    return bp, report
