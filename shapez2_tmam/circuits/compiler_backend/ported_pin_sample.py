"""按整厂八相位时钟同步采样一组有线信号。"""

from copy import deepcopy

from .ported_auto_scan import _BITS
from .ported_closure_logic import _model
from .ported_floor_overlay import wire_in_place
from .ported_layout import Notch
from .ported_pin_enum import _BANK, _overlap_controls, _place, _register

_CLOCK = {name: (8 + i, 0) for i, name in enumerate(_BANK)}


def _bank(size, forward):
    fields = tuple(f'f{i}' for i in range(size))
    model = _register(fields)
    inputs = {name: Notch(8 + i, 2, 0, 'N') for i, name in enumerate(fields)}
    outputs: dict[str, tuple[int, int] | Notch] = {
        name: Notch(8 + i, 17, 0, 'S') for i, name in enumerate(fields)
    }
    inputs = {f'data_{name}': pin for name, pin in inputs.items()} | _CLOCK
    if forward:
        model.outputs.update({name: model.inputs[name] for name in _BANK})
        outputs.update(_CLOCK)
    return _place(model, inputs=inputs, outputs=outputs, control=True, separate=False, stride=1, aligned=True)


def build(fields, *, local_clock=True, forward_clock=False):
    """第 2～3 相采样整组输入，第 5～6 相提交至 A 组。"""
    fields = tuple(fields)
    groups = tuple(fields[i:i + 3] for i in range(0, len(fields), 3))
    parts, nets = {}, {}
    if local_clock:
        clock = _model(_BITS, lambda c, p: _overlap_controls(c, p | {'enable': p['armed']}))
        parts['clock'] = (*_place(clock, outputs=_CLOCK, separate=False), (0, 0))
    for i, names in enumerate(groups):
        name = f'bank{i}'
        board, ports = deepcopy(_bank(len(names), forward_clock or i + 1 < len(groups)))
        ports['inputs'] = {**{field: ports['inputs'][f'data_f{j}'] for j, field in enumerate(names)},
                           **{pin: ports['inputs'][pin] for pin in _BANK}}
        ports['outputs'] = {**{field: ports['outputs'][f'f{j}'] for j, field in enumerate(names)},
                            **{pin: ports['outputs'][pin] for pin in _BANK if pin in ports['outputs']}}
        ports['observe'] = {field: ports['outputs'][field] for field in names}
        parts[name] = board, ports, (i + int(local_clock), 0)
        if i or local_clock:
            before = f'bank{i - 1}' if i else 'clock'
            for pin in _BANK:
                nets[before, pin] = [(name, pin)]
    return wire_in_place(parts, nets, {}, (0, 0, len(parts), 1), blank_cost=1, existing_docks=True)
