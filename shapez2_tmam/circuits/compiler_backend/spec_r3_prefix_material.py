"""Read a current layer and its supports from the four packed order columns."""

from functools import cache

from ...synthesis.physics import Rules
from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq
from .ported_direct_root import _inputs
from .spec_r3_half_words import peel_word_cell
from .spec_r3_prefix import _nullable_pair
from .spec_r3_scan_inputs import _rotate_slice
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, compile_cell

MARKER_OUTPUTS = {'marker': 'material_current.value', 'mate_marker': 'material_mate.value',
                  'use_left': 'material_turns.use_left'}


@cache
def _turns_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('quadrant', 'cut'))
    q, cut = inputs.values()
    n = CornerProgram(circuit)
    odd = n.or_(_eq(circuit, q, Literal(1)), _eq(circuit, q, Literal(3)))
    opposite = circuit.add('LogicGateCompare', q, Literal(2), config='Ag==')
    use_left = circuit.add('LogicGateXOr', odd, cut)
    return compile_cell(circuit, inputs, {'odd': odd, 'opposite': opposite, 'use_left': use_left},
                        size=(9, 8))


@cache
def _mate_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('row', 'use_left'))
    row, use_left = inputs.values()
    left = circuit.add('VirtualRotator', row)
    right = circuit.add('VirtualRotatorCCW', row)
    return compile_cell(circuit, inputs, {'value': _choose(circuit, use_left, left, right)}, size=(7, 6))


@cache
def _support_key():
    circuit = Circuit()
    inputs = _inputs(circuit, ('upper', 'lower'))
    upper, lower = (circuit.add('VirtualAnalyzer', row) for row in inputs.values())
    key = _nullable_pair(circuit, lower, upper)
    return compile_cell(circuit, inputs, {'value': key}, size=(9, 8))


@cache
def _support_rom():
    parse = Rules(4, 5).parse
    records = []
    for lower in (None, 'Cu', 'Ru', 'Su', 'Wu'):
        ordinary = 'Cu' if lower == 'Cu' else 'Ru'
        markers = ((ordinary, 'Ru'), ('P-', 'Wu'))
        if lower == 'Cu':
            markers += (('Su', 'Su'),)
        for tag, upper in markers:
            key = (lower + '------:' if lower else '') + upper + '------'
            records.append((parse(key), parse(tag + '------')))
    return lookup_cell(records, size=(5, 12), key_pad=(2, 0), result_pad=(2, 0))


def material_tiles(links, *, page, x, y):
    """One split and two layer selectors shared by both columns.

    Level 1 leaves the lower row silent. On higher levels the bottom cell
    exists iff its marker differs from Cu. Every real crystal is encoded Wu.
    """
    peel = Instance('material_peel', peel_word_cell(), {'word': links['word']})
    turns = Instance('material_turns', _turns_cell(), {name: links[name] for name in ('quadrant', 'cut')})
    tiles = [(peel, page, x + 4, y + 17), (turns, page, x + 1, y)]
    for index, name in enumerate(('upper', 'lower')):
        select = Instance('material_' + name, slot_select_cell(range(index + 1, index + 6)), {
            'address': links['level'], **{f'slot{z}': f'material_peel.layer{z}' for z in range(5)},
        })
        odd = Instance('turn_' + name, _rotate_slice(twice=False), {
            'row': f'{select.name}.value', 'turn': 'material_turns.odd',
        })
        orient = Instance('orient_' + name, _rotate_slice(twice=True), {
            'row': f'{odd.name}.value', 'turn': 'material_turns.opposite',
        })
        mate = Instance('mate_' + name, _mate_cell(), {
            'row': f'{orient.name}.value', 'use_left': MARKER_OUTPUTS['use_left'],
        })
        row = y + 13 * index
        tiles.extend(((select, page, x + 12, row + (0 if index == 0 else 6)),
                      (odd, page, x + 20, row), (orient, page, x + 31, row), (mate, page, x + 42, row)))
    for name, source, row in (('current', 'orient', y), ('mate', 'mate', y + 14)):
        key = Instance('material_key_' + name, _support_key(), {
            side: f'{source}_{side}.value' for side in ('upper', 'lower')
        })
        marker = Instance('material_' + name, _support_rom(), {'key': f'{key.name}.value'})
        tiles.extend(((key, page, x + 52, row), (marker, page, x + 63, row)))
    return tuple(tiles)
