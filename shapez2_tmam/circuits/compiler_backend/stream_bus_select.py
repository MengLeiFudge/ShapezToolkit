"""用三层共键总线实现五槽或六槽选择。"""

from ..circuit import Circuit, constant
from .ported_direct_root import _inputs
from .stream_bus import BusStencil


def slot_select_cell(keys=range(6), *, north=False):
    """比较五个或六个互异整数键，发布匹配的数据值。"""
    keys = tuple(keys)
    if len(keys) not in (5, 6) or any(type(key) is not int for key in keys) or len(set(keys)) != len(keys):
        raise ValueError('槽选择需要五个或六个不同的整数键')
    circuit = Circuit()
    inputs = _inputs(circuit, ('address', *(f'slot{i}' for i in range(len(keys)))))
    stencil = BusStencil((5, 8))
    slots = []
    address = inputs['address']
    for z in range(3):
        stencil.trace(address, (0, 0, z), (0, 4 if len(keys) > 2 * z + 1 else 2, z))
        stencil.trace('value', (4, 0 if north and z == 0 else 3, z), (4, 7, z))
        for j in range(2):
            i, y = 2*z + j, 2 + 2*j
            if i >= len(keys):
                break
            index = circuit.add('ConstantSignal', config=constant(keys[i]))
            equal = circuit.add('LogicGateCompare', index, address, config='AQ==')
            value = circuit.add('LogicGateIf', inputs[f'slot{i}'], equal)
            slots.append(value)
            stencil.gate(circuit, index.node, (3, y, z), 2)
            stencil.gate(circuit, equal.node, (2, y, z), 1)
            stencil.gate(circuit, value.node, (2, y+1, z))
            stencil.trace(address, (0, y, z), (1, y, z))
            stencil.board.wire((1, y, z), address, 0)
            data = f'slot{i}'
            stencil.pad(data, data, (0, y+1, z), 2)
            stencil.trace(data, (0, y+1, z), (1, y+1, z))
            stencil.board.wire((1, y+1, z), data, 0)
            stencil.trace('value', (3, y+1, z), (4, y+1, z))
            stencil.board.wire((3, y+1, z), 'value', 2)
    for z in range(3):
        stencil.trace(address, (0, 0, z), (2, 0, z))
        stencil.trace('value', (1, 7, z), (4, 7, z))
    for lo, x in enumerate((1, 2)):
        for net, row, side in ((address, 0, 1), ('value', 7, 3)):
            stencil.via(x, row + (1 if side == 1 else -1), lo, side)
            stencil.board.wire((x, row, lo), net, side)
            stencil.board.wire((x, row, lo+1), net, side)
    stencil.pad('address', address, (0, 0, 0), 2)
    stencil.pad('value', 'value', (4, 0, 0) if north else (4, 7, 0), 3 if north else 1)
    circuit.aliases.append(tuple(slots))
    return stencil.finish(circuit, inputs, {'value': slots[0]})
