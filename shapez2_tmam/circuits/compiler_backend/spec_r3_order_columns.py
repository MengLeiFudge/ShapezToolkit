"""从冻结的五原层材料包读取四条列词与全图晶体标记。"""

from functools import cache

from ...synthesis.physics import Rules
from ..circuit import Circuit
from ..corner_program import CornerProgram
from .ported_closure_logic import _eq
from .ported_direct_root import _inputs
from .spec_r3_half_words import peel_word_cell
from .stream_pack import Instance, assemble_placed, compile_cell

_ORDER = 'word'
_WORDS = tuple(f'word{q}' for q in range(4))
OUTPUTS = {name: f'order_column{q}.value' for q, name in enumerate(_WORDS)} | {
    'has_crystal': 'order_crystal.value',
}
ROUTE_FIRST = (*(f'order_split{q}.layer{z}' for q in range(4) for z in range(5)),
               *(OUTPUTS[name] for name in _WORDS))


@cache
def _extract(quadrant):
    circuit = Circuit()
    inputs = _inputs(circuit, (_ORDER,))
    word = inputs[_ORDER]
    for _ in range(quadrant):
        word = circuit.add('VirtualRotatorCCW', word)
    # Cu/Ru/Su/Wu 占满各层。切半只隔离列，保持原层号。
    half = circuit.add('VirtualHalfCutter', word)
    turned = circuit.add('VirtualRotator', half)
    corner = circuit.add('VirtualHalfCutter', turned)
    value = circuit.add('VirtualRotatorCCW', corner)
    return compile_cell(circuit, inputs, {'value': value}, size=(9, 7),
                        facing={'word': (1, 0, 'W'), 'value': (4, 0, 'E')})


@cache
def _crystal_group(count):
    circuit = Circuit()
    inputs = _inputs(circuit, tuple(f'in{i}' for i in range(count)))
    n = CornerProgram(circuit)
    crystal = n.const(Rules(4, 5).parse('Wu------'))
    found = n.or_(*(_eq(circuit, value, crystal) for value in inputs.values()))
    return compile_cell(circuit, inputs, {'value': found}, size=(10, 8))


@cache
def _or_pair():
    circuit = Circuit()
    inputs = _inputs(circuit, ('in0', 'in1'))
    value = circuit.add('LogicGateOr', *inputs.values())
    return compile_cell(circuit, inputs, {'value': value}, size=(7, 8))


def column_tiles(word, *, page, x, y):
    """提供同一份冻结材料包的原列序词与晶体标记。"""
    tiles = []
    for q, col in enumerate(_WORDS):
        column = Instance(f'order_column{q}', _extract(q), {_ORDER: word})
        peel = Instance(f'order_split{q}', peel_word_cell(), {_ORDER: OUTPUTS[col]})
        low = Instance(f'order_low{q}', _crystal_group(3), {
            f'in{i}': f'{peel.name}.layer{i}' for i in range(3)})
        high = Instance(f'order_high{q}', _crystal_group(2), {
            f'in{i}': f'{peel.name}.layer{i + 3}' for i in range(2)})
        flag = Instance(f'order_flag{q}', _or_pair(), {'in0': f'{low.name}.value', 'in1': f'{high.name}.value'})
        col_x = x + 24 * (q % 2)
        row_y = y + 22 * (q // 2)
        tiles.extend(((column, page, col_x, row_y + 13), (peel, page, col_x + 11, row_y + 10),
                      (low, page, col_x, row_y), (high, page, col_x + 12, row_y),
                      (flag, page, col_x + 10, row_y + 14)))
    for pair in range(2):
        any_pair = Instance(f'order_pair{pair}', _or_pair(), {f'in{i}': f'order_flag{2 * pair + i}.value' for i in range(2)})
        tiles.append((any_pair, page, x + 44, y + 22 * pair + 11))
    crystal = Instance('order_crystal', _or_pair(), {f'in{i}': f'order_pair{i}.value' for i in range(2)})
    return (*tiles, (crystal, page, x + 44, y + 43)), OUTPUTS


def build():
    tiles, outputs = column_tiles(_ORDER, page=0, x=2, y=2)
    assembly = assemble_placed(tiles, inputs=(_ORDER,), outputs=outputs, foundation='Foundation_3x3', backfill=True,
                               route_budget=3000, route_first=(*ROUTE_FIRST, _ORDER))
    assembly.report['components'] = {'order_columns': [0]}
    return assembly
