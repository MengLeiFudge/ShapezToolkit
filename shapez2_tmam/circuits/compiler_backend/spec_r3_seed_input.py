"""从冻结的五层材料包选一对相邻列，给含晶种子回授供词和初始高度。"""

from functools import cache

from ..circuit import Circuit, constant
from .ported_closure_logic import _CRYSTAL, _choose, _eq, _lt
from .ported_direct_root import _inputs
from .spec_r3_half_words import peel_word_cell
from .spec_r3_scan_inputs import _rotate_slice
from .stream_bus import BusStencil
from .stream_pack import Instance, assemble_placed, compile_cell

INPUTS = ('word', 'cut', 'pair')


@cache
def _corner(*, right):
    circuit = Circuit()
    inputs = _inputs(circuit, ('word',))
    word = inputs['word']
    if right:
        word = circuit.add('VirtualRotatorCCW', word)
    side = circuit.add('VirtualHalfCutter', word)
    turned = circuit.add('VirtualRotator', side)
    corner = circuit.add('VirtualHalfCutter', turned)
    value = circuit.add('VirtualRotatorCCW', corner)
    # 打包列在每个原层都有非晶标记。两次切半后所选列保持原层号。
    return compile_cell(circuit, inputs, {'word_out': value}, size=(9, 6))


@cache
def _height_step(level):
    circuit = Circuit()
    inputs = _inputs(circuit, ('marker', 'lower') if level > 1 else ('marker',))
    stencil = BusStencil((8, 8))
    board = stencil.board
    marker = inputs['marker']
    crystal = circuit.add('ConstantSignal', config=constant(_CRYSTAL.value))
    index = circuit.add('ConstantSignal', config=constant(level))
    lower = inputs.get('lower')
    if lower is None:
        lower = circuit.add('ConstantSignal', config=constant(0))
        stencil.gate(circuit, lower.node, (5, 5, 0), 3)
    else:
        stencil.via(5, 6, 0, 1)
        board.wire((5, 5, 0), lower, 1)
        board.wire((5, 5, 1), lower, 1)
        stencil.trace(lower, (5, 5, 1), (6, 5, 1), (6, 7, 1))
        stencil.pad('lower', lower, (6, 7, 1), 1)
        stencil.trace(lower, (5, 5, 0), (5, 4, 0))
    found = _eq(circuit, marker, crystal)
    absent = circuit.add('LogicGateNot', found)
    here = circuit.add('LogicGateIf', index, found)
    previous = circuit.add('LogicGateIf', lower, absent)
    circuit.aliases.append((here, previous))
    for gate, site, rotation in ((crystal, (1, 2, 0), 0), (index, (1, 4, 0), 0),
                                 (found, (2, 2, 0), 1), (absent, (4, 3, 0), 0),
                                 (here, (3, 4, 0), 0), (previous, (6, 4, 0), 0)):
        stencil.gate(circuit, gate.node, site, rotation)
    stencil.pad('marker', marker, (2, 0, 0), 3)
    stencil.trace(marker, (2, 0, 0), (2, 1, 0), (3, 1, 0), (3, 2, 0))
    board.wire((3, 2, 0), marker, 2)
    board.wire((2, 3, 0), found, 3)
    stencil.trace(found, (2, 3, 0), (3, 3, 0))
    board.wire((3, 3, 0), found, 0)
    board.wire((3, 3, 0), found, 1)
    board.wire((2, 4, 0), index, 2)
    board.wire((2, 4, 0), index, 0)
    board.wire((5, 3, 0), absent, 2)
    stencil.trace(absent, (5, 3, 0), (6, 3, 0))
    board.wire((6, 3, 0), absent, 1)
    board.wire((5, 4, 0), lower, 0)
    if level == 1:
        board.wire((5, 4, 0), lower, 1)
    board.wire((4, 4, 0), here, 2)
    board.wire((7, 4, 0), here, 2)
    stencil.trace(here, (4, 4, 0), (4, 7, 0), (7, 7, 0), (7, 4, 0))
    stencil.pad('height', here, (7, 7, 0), 0)
    return stencil.finish(circuit, inputs, {'height': here})


@cache
def _swap():
    circuit = Circuit()
    inputs = _inputs(circuit, ('left_h', 'right_h'))
    swap = _lt(circuit, inputs['right_h'], inputs['left_h'])
    return compile_cell(circuit, inputs, {'swap': swap}, size=(5, 5))


@cache
def _order():
    circuit = Circuit()
    inputs = _inputs(circuit, ('swap', 'left', 'right'))
    swap, left, right = inputs.values()
    return compile_cell(circuit, inputs, {'low': _choose(circuit, swap, right, left),
                                          'high': _choose(circuit, swap, left, right)}, size=(8, 7))


def seed_input_tiles(links, *, page, x, y, square=False):
    """`cut + 2*pair` 选配对首列。同高时保持列序。"""
    odd = Instance('seed_input_odd', _rotate_slice(twice=False), {'row': links['word'], 'turn': links['cut']})
    turn = Instance('seed_input_turn', _rotate_slice(twice=True), {'row': 'seed_input_odd.value', 'turn': links['pair']})
    tiles = [(odd, page, x, y), (turn, page, x + 11, y)]
    for right, side in enumerate(('left', 'right')):
        corner = Instance(f'seed_input_{side}', _corner(right=bool(right)), {'word': 'seed_input_turn.value'})
        peel = Instance(f'seed_input_peel_{side}', peel_word_cell(), {'word': f'{corner.name}.word_out'})
        row = y + (24 if square else 16) * right
        tiles.extend(((corner, page, x + 22, row), (peel, page, x + 23, row + 9)))
        for i in range(5):
            pins = {'marker': f'{peel.name}.layer{i}'}
            if i:
                pins['lower'] = f'seed_height_{side}_{i - 1}.height'
            step = Instance(f'seed_height_{side}_{i}', _height_step(i + 1), pins)
            pitch = 2 if square else 3
            tiles.append((step, page, x + 33 + 10 * (i % pitch), row + 8 * (i // pitch)))
    heights = {f'{side}_h': f'seed_height_{side}_4.height' for side in ('left', 'right')}
    swap = Instance('seed_input_compare', _swap(), heights)
    word_order = Instance('seed_input_words', _order(), {
        'swap': 'seed_input_compare.swap', **{side: f'seed_input_{side}.word_out' for side in ('left', 'right')},
    })
    height_order = Instance('seed_input_heights', _order(), {
        'swap': 'seed_input_compare.swap', **{side: heights[f'{side}_h'] for side in ('left', 'right')},
    })
    outputs = dict(low='seed_input_words.low', high='seed_input_words.high',
                   initial_required='seed_input_heights.low', ceiling='seed_input_heights.high',
                   swap='seed_input_compare.swap')
    if square:
        return (*tiles, (swap, page, x + 11, y + 29), (word_order, page, x + 1, y + 15),
                (height_order, page, x + 22, y + 38)), outputs
    return (*tiles, (swap, page, x + 65, y + 8), (word_order, page, x + 1, y + 15),
            (height_order, page, x + 63, y + 18)), outputs


def build():
    tiles, outputs = seed_input_tiles(dict(zip(INPUTS, INPUTS, strict=True)), page=0, x=1, y=1)
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
                               route_budget=3000, route_first=('seed_input_turn.value', 'seed_input_left.word_out',
                                                               'seed_input_right.word_out'))
    assembly.report['components'] = {'seed_input': [0]}
    return assembly
