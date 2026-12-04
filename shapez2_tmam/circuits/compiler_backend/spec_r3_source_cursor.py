"""有线单列游标，按确认顺序遍历 R3 单针或双针来源页。"""

from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _eq, _gate
from .ported_direct_root import _inputs
from .spec_r3_acbc_output import _advance
from .spec_r3_prefix_ring import RING_BANK
from .spec_r3_rom import _RANK_COLORS, merge_source_payload, source_layout
from .stream_bus_register import snapshot_register_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell

_RANK = 'source_cursor.out_f0'
INPUTS = (*RING_BANK, 'word', 'double', 'run', 'ack')
OUTPUTS = {'rank': _RANK, 'payload': 'main.value', 'valid': 'source_status.valid', 'done': 'source_status.done'}


@cache
def _address_flags():
    circuit = Circuit()
    inputs = _inputs(circuit, ('rank', 'ack'))
    empty = circuit.add('ConstantSignal', config=constant(None))
    outputs = {'start': _eq(circuit, inputs['rank'], empty), 'confirm': _eq(circuit, inputs['rank'], inputs['ack'])}
    return compile_cell(circuit, inputs, outputs, size=(8, 7), feedback_safe=True)


@cache
def _status():
    circuit = Circuit()
    inputs = _inputs(circuit, ('start', 'run', 'payload'))
    n = CornerProgram(circuit)
    active = n.and_(inputs['run'], n.not_(inputs['start']))
    empty = circuit.add('ConstantSignal', config=constant(None))
    hit = circuit.add('LogicGateCompare', inputs['payload'], empty, config='Bg==')
    outputs = {'valid': n.and_(active, hit), 'done': n.and_(active, n.not_(hit))}
    return compile_cell(circuit, inputs, outputs, size=(10, 9), feedback_safe=True)


@cache
def _request():
    circuit = Circuit()
    inputs = _inputs(circuit, ('start', 'run', 'valid', 'confirm'))
    n = CornerProgram(circuit)
    advance = n.or_(inputs['start'], n.and_(inputs['valid'], inputs['confirm']))
    outputs = {'keep': n.and_(inputs['run'], n.not_(advance)), 'take': n.and_(inputs['run'], advance)}
    return compile_cell(circuit, inputs, outputs, size=(11, 9), feedback_safe=True)


def build():
    """保持 word 和页号至 done。换词时在 B 装载窗拉低 run，并撤销上一轮 ack。"""
    rom, _, _, foundation = source_layout()
    tiles = tuple((Instance(tile.name, tile.cell, {name: 'source_color.value' if net == 'rank_color' else net
                                                  for name, net in tile.inputs.items()}), page, x, y)
                  for tile, page, x, y in rom)
    ranks = tuple(enumerate(f'color:{color}' for color in _RANK_COLORS))
    rank_next = ((None, 0), *((i, i + 1) for i in range(len(ranks))))
    color = Instance('source_color', lookup_cell(ranks, size=(5, 9), key_pad=(2, 0), result_pad=(2, 0)), {'key': _RANK})
    following = Instance('source_following', lookup_cell(rank_next, size=(5, 10), key_pad=(2, 0), result_pad=(2, 0)),
                         {'key': _RANK})
    flags = Instance('source_flags', _address_flags(), {'rank': _RANK, 'ack': 'ack'})
    status = Instance('source_status', _status(), {'start': 'source_flags.start', 'run': 'run', 'payload': 'main.value'})
    request = Instance('source_request', _request(), {'start': 'source_flags.start', 'run': 'run',
                                                      'valid': 'source_status.valid', 'confirm': 'source_flags.confirm'})
    advance = Instance('source_next', _advance(), {'keep': 'source_request.keep', 'take': 'source_request.take',
                                                   'current': _RANK, 'following': 'source_following.value'})
    cursor = Instance('source_cursor', snapshot_register_cell(1), dict(zip(RING_BANK, RING_BANK, strict=True))
                      | {'f0': 'source_next.value'})
    tiles = (*tiles, (color, 1, 2, 1), (following, 1, 16, 21), (flags, 1, 15, 1), (status, 1, 2, 13),
             (request, 1, 13, 10), (advance, 1, 25, 11), (cursor, 1, 21, 20))
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=OUTPUTS, foundation=foundation, backfill=True,
                               grid=((0, 0), (1, 0)), route_budget=2800,
                               route_first=(*RING_BANK, 'address.key', 'main.value', 'source_color.value',
                                            _RANK, 'source_next.value', 'source_flags.start'))
    merge_source_payload(assembly, tiles)
    assembly.report['components'] = {'rom': [0], 'cursor': [1]}
    return assembly
