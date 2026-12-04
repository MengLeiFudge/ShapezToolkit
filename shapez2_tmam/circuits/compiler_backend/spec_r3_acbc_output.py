"""按冻结的 AC/BC 计划发出半形、Hybrid 行、填晶与顶针命令。"""

from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _eq, _gate
from .ported_direct_root import _inputs
from .spec_r3_prefix_ring import RING_BANK
from .stream_bus_register import snapshot_register_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell

SLOTS = ('front', 'back', 'cut', *(name for section in range(3)
         for name in (f'fill{section}', *(f'hybrid{section}_{z}' for z in range(5)))))
FRONT, BACK, JOIN, FILL, STACK, PIN = range(1, 7)
# 半形交给两条实体工道。两半都已就绪时，JOIN 按切向执行交换并转回原坐标。
_STEPS: list[tuple[int, int | None, int]] = [(FRONT, 0, 0), (BACK, 1, 0), (JOIN, 2, 0)]
for _section in range(3):
    if _section:
        _STEPS.append((PIN, None, _section))
    _base = 3 + 6 * _section
    _STEPS.extend(((FILL, _base, _section), *((STACK, _base + z, _section) for z in range(1, 6))))
STEPS = tuple(_STEPS)
_DONE = len(STEPS) + 1
_ADDRESS = 'acbc_cursor.out_f0'
INPUTS = (*RING_BANK, 'run', 'pins', 'value', 'ack')
OUTPUTS = {'read_slot': 'acbc_slot.value', 'ticket': 'acbc_offer.ticket', 'operation': 'acbc_offer.operation',
           'operand': 'acbc_operand.value_out', 'done': 'acbc_ready.done'}


@cache
def _ready():
    circuit = Circuit()
    inputs = _inputs(circuit, ('address', 'ack', 'run'))
    address, ack, run = inputs.values()
    done_state = circuit.add('ConstantSignal', config=constant(_DONE))
    complete = _eq(circuit, address, done_state)
    outputs = {'confirmed': _eq(circuit, address, ack), 'done': _gate(circuit, 'And', complete, run)}
    return compile_cell(circuit, inputs, outputs, size=(8, 6), feedback_safe=True)


@cache
def _bounds():
    circuit = Circuit()
    inputs = _inputs(circuit, ('run', 'required', 'pins'))
    n = CornerProgram(circuit)
    empty = circuit.add('ConstantSignal', config=constant(None))
    enough = circuit.add('LogicGateCompare', inputs['pins'], inputs['required'], config='Ag==')
    scheduled = circuit.add('LogicGateCompare', inputs['required'], empty, config='Bg==')
    active = n.and_(inputs['run'], scheduled, enough)
    return compile_cell(circuit, inputs, {'active': active}, size=(10, 8), feedback_safe=True)


@cache
def _permit():
    circuit = Circuit()
    inputs = _inputs(circuit, ('allow', 'data', 'value'))
    n = CornerProgram(circuit)
    empty = circuit.add('ConstantSignal', config=constant(None))
    present = circuit.add('LogicGateCompare', inputs['value'], empty, config='Bg==')
    active = n.and_(inputs['allow'], n.or_(n.not_(inputs['data']), present))
    return compile_cell(circuit, inputs, {'active': active}, size=(10, 8), feedback_safe=True)


@cache
def _offer():
    circuit = Circuit()
    inputs = _inputs(circuit, ('active', 'address', 'opcode'))
    outputs = {name: _gate(circuit, 'If', inputs[field], inputs['active'])
               for name, field in (('ticket', 'address'), ('operation', 'opcode'))}
    return compile_cell(circuit, inputs, outputs, size=(7, 6))


@cache
def _operand():
    circuit = Circuit()
    inputs = _inputs(circuit, ('active', 'data', 'value'))
    enabled = _gate(circuit, 'And', inputs['active'], inputs['data'])
    return compile_cell(circuit, inputs, {'value_out': _gate(circuit, 'If', inputs['value'], enabled)}, size=(7, 6))


@cache
def _decision():
    circuit = Circuit()
    inputs = _inputs(circuit, ('run', 'active', 'confirmed'))
    n = CornerProgram(circuit)
    hold = n.and_(inputs['active'], n.not_(inputs['confirmed']))
    outputs = {'keep': n.and_(inputs['run'], hold), 'take': n.and_(inputs['run'], n.not_(hold))}
    return compile_cell(circuit, inputs, outputs, size=(9, 8), feedback_safe=True)


@cache
def _advance():
    circuit = Circuit()
    inputs = _inputs(circuit, ('keep', 'take', 'current', 'following'))
    keep = _gate(circuit, 'If', inputs['current'], inputs['keep'])
    take = _gate(circuit, 'If', inputs['following'], inputs['take'])
    circuit.aliases.append((keep, take))
    return compile_cell(circuit, inputs, {'value': keep}, size=(8, 7), feedback_safe=True)


def _lookup(name, field, height):
    records = ((i, row[field]) for i, row in enumerate(STEPS, 1) if row[field] is not None)
    return Instance(f'acbc_{name}', lookup_cell(tuple(records), size=(5, height), key_pad=(2, 0), result_pad=(2, 0)),
                    {'key': _ADDRESS})


def output_tiles(links, *, page, x, y):
    """按 read_slot 取冻结计划，操作数保持到工道同号应答。"""
    next_rows = ((None, 1), *((i, min(i + 1, _DONE)) for i in range(1, _DONE + 1)))
    successor = Instance('acbc_successor', lookup_cell(next_rows, size=(5, 27), key_pad=(2, 0), result_pad=(2, 0)),
                         {'key': _ADDRESS})
    active = 'acbc_permit.active'
    plan = (
        (successor, 0, 1, 3), (_lookup('opcode', 0, 27), 0, 9, 3),
        (_lookup('slot', 1, 27), 0, 17, 3), (_lookup('required', 2, 27), 0, 25, 3),
        (Instance('acbc_data', lookup_cell(tuple((i, 1) for i, row in enumerate(STEPS, 1) if row[1] is not None),
                                          size=(5, 24), key_pad=(2, 0), result_pad=(2, 0)), {'key': _ADDRESS}), 0, 33, 3),
        (Instance('acbc_ready', _ready(), {'address': _ADDRESS, 'ack': 'ack', 'run': 'run'}), 0, 41, 2),
        (Instance('acbc_bounds', _bounds(), {'run': 'run', 'required': 'acbc_required.value', 'pins': 'pins'}), 0, 52, 2),
        (Instance('acbc_permit', _permit(), {'allow': 'acbc_bounds.active',
                                             'data': 'acbc_data.value', 'value': 'value'}), 0, 41, 12),
        (Instance('acbc_decide', _decision(), {'run': 'run', 'active': active,
                                             'confirmed': 'acbc_ready.confirmed'}), 0, 41, 23),
        (Instance('acbc_next', _advance(), {'keep': 'acbc_decide.keep', 'take': 'acbc_decide.take',
                                           'current': _ADDRESS, 'following': 'acbc_successor.value'}), 0, 53, 12),
        (Instance('acbc_offer', _offer(), {'active': active, 'address': _ADDRESS,
                                          'opcode': 'acbc_opcode.value'}), 0, 53, 22),
        (Instance('acbc_operand', _operand(), {'active': active, 'data': 'acbc_data.value', 'value': 'value'}), 0, 64, 22),
        (Instance('acbc_cursor', snapshot_register_cell(1), dict(zip(RING_BANK, RING_BANK, strict=True))
                  | {'f0': 'acbc_next.value'}), 0, 64, 4),
    )
    return tuple((Instance(tile.name, tile.cell, {name: links.get(net, net) for name, net in tile.inputs.items()}),
                  page, x + tx, y + ty) for tile, _, tx, ty in plan), OUTPUTS


def build():
    """新订单在 B 组装载窗清零 run，并撤销上一订单的 ack 后开始发令。"""
    tiles, outputs = output_tiles(dict(zip(INPUTS, INPUTS, strict=True)), page=0, x=0, y=0)
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
                               route_budget=2500, route_first=(_ADDRESS, 'acbc_next.value', 'acbc_permit.active', 'run'))
    assembly.report['components'] = {'acbc': [0]}
    return assembly
