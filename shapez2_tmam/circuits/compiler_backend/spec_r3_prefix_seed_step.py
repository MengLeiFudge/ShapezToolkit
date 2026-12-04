"""共享前缀种子的单层递推元件集。整列原词各拆一层，层号由外部动态给出。

与闭包种子同义：`ported_closure_logic._seed_material` 的接地相位改为层号等于一，
`_seed_update` 的高度比较改为与动态层号比较。拆层、两列比较、单列见证、
本层覆盖与记账各自成件，元件内不展开整段递推；元件内常量都落成常量器件。
"""

from functools import cache

from ..circuit import Circuit, Literal, Ref, constant
from ..half_circuit import _combine
from .ported_closure_logic import _CRYSTAL, _EMPTY, _PIN, _PLAIN, _choose, _eq, _gate
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_pack import Instance, compile_cell

INPUTS = ('low', 'high', 'level', 'required', 'ceiling', 'candidate', 'supported')
OUTPUTS = {'low': 'seed_peel_low.word_out', 'high': 'seed_peel_high.word_out',
           'required': 'seed_required.value', 'candidate': 'seed_next.candidate_out',
           'supported': 'seed_next.supported_out'}


def _const(circuit, value):
    """元件内常量改用器件，悬空常量端口无法在矩形内布线。"""
    return circuit.add('ConstantSignal', config=constant(value.value))


@cache
def _peel_cell():
    """东侧送出只拆一层的余词，两份北侧标记用于本层支撑判定。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('word',))
    word = inputs['word']
    stencil = BusStencil((5, 4))
    stencil.pad('word', word, (0, 3, 0), 2)
    stencil.board.wire((0, 3, 0), word, 0)
    upper = circuit.add('VirtualUnstacker', word)
    lower = circuit.add('VirtualUnstacker', upper)
    stencil.gate(circuit, upper.node, (1, 3, 0))
    stencil.gate(circuit, lower.node, (3, 2, 0))
    current, below = Ref(upper.node, 1), Ref(lower.node, 1)
    for name, marker, column, row in (('current', current, 1, 2), ('below', below, 3, 1)):
        stencil.board.wire((column, row, 0), marker, 1)
        stencil.trace(marker, (column, row, 0), (column, 0, 0))
        stencil.pad(name, marker, (column, 0, 0), 3)
    stencil.board.wire((2, 3, 0), upper, 2)
    stencil.trace(upper, (4, 3, 0), (2, 3, 0), (2, 2, 0))
    stencil.board.wire((2, 2, 0), upper, 0)
    stencil.pad('word_out', upper, (4, 3, 0), 0)
    return stencil.finish(circuit, inputs, {'word_out': upper, 'current': current, 'below': below})


@cache
def _compare_cell():
    """两列材料标记的比较：见过晶体、它与下层同晶相连、当前是否接地相位。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('low_current', 'high_current', 'low_below', 'high_below', 'level'))
    crystal = _const(circuit, _CRYSTAL)
    low_crystal = _eq(circuit, inputs['low_current'], crystal)
    high_crystal = _eq(circuit, inputs['high_current'], crystal)
    seen = _gate(circuit, 'Or', low_crystal, high_crystal)
    linked = _gate(circuit, 'Or',
                   _gate(circuit, 'And', low_crystal, _eq(circuit, inputs['low_below'], crystal)),
                   _gate(circuit, 'And', high_crystal, _eq(circuit, inputs['high_below'], crystal)))
    ground = _eq(circuit, inputs['level'], _const(circuit, Literal(1)))
    return compile_cell(circuit, inputs, {'seen': seen, 'linked': linked, 'ground': ground}, size=(13, 8), facing={
        'low_current': (1, 0), 'low_below': (3, 0), 'high_current': (5, 2, 'S'),
        'high_below': (8, 1, 'S'), 'level': (11, 1, 'N'),
    })


@cache
def _support_below_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('below', 'linked', 'ground'))
    occupied = _gate(circuit, 'Not', _eq(circuit, inputs['below'], _const(circuit, _EMPTY)))
    pin = _eq(circuit, inputs['below'], _const(circuit, _PIN))
    support = _gate(circuit, 'Or', pin, _gate(circuit, 'And', occupied, _gate(circuit, 'Not', inputs['linked'])))
    usable = _gate(circuit, 'Or', inputs['ground'], support)
    return compile_cell(circuit, inputs, {'usable': usable}, size=(10, 8))


@cache
def _witness_cell(*, want_plain):
    circuit = Circuit()
    inputs = _inputs(circuit, ('current', 'usable'))
    ordinary = _eq(circuit, inputs['current'], _const(circuit, _PLAIN))
    crystal = _eq(circuit, inputs['current'], _const(circuit, _CRYSTAL))
    material = _gate(circuit, 'Or', ordinary, crystal)
    outputs = {'witness': _gate(circuit, 'And', material, inputs['usable'])}
    if want_plain:
        outputs['plain'] = _gate(circuit, 'And', ordinary, inputs['usable'])
    return compile_cell(circuit, inputs, outputs, size=(10, 7))


@cache
def _covered_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('witness', 'height', 'level'))
    kept = circuit.add('LogicGateCompare', inputs['height'], inputs['level'], config='Ag==')
    covered = _gate(circuit, 'And', inputs['witness'], kept)
    return compile_cell(circuit, inputs, {'covered': covered}, size=(8, 7), feedback_safe=True)


@cache
def _support_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('left', 'right', 'supported'))
    supported = _combine(circuit, 'LogicGateOr', list(inputs.values()))
    return compile_cell(circuit, inputs, {'next_supported': supported}, size=(8, 7), feedback_safe=True)


@cache
def _needs_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('supported', 'seen', 'linked', 'required'))
    needs = _combine(circuit, 'LogicGateAnd', [
        inputs['seen'], _gate(circuit, 'Not', inputs['linked']),
        _gate(circuit, 'Not', inputs['supported']),
        circuit.add('LogicGateCompare', inputs['required'], _const(circuit, Literal(0)), config='Ag=='),
    ])
    return compile_cell(circuit, inputs, {'value': needs}, size=(10, 9), feedback_safe=True)


@cache
def _select_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('select', 'yes', 'no'))
    value = _choose(circuit, inputs['select'], inputs['yes'], inputs['no'])
    return compile_cell(circuit, inputs, {'value': value}, size=(7, 7), feedback_safe=True)


@cache
def _next_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('linked', 'found', 'supported'))
    outputs = {'candidate_out': _choose(circuit, inputs['linked'], inputs['found'], _const(circuit, Literal(-1))),
               'supported_out': _gate(circuit, 'And', inputs['linked'], inputs['supported'])}
    return compile_cell(circuit, inputs, outputs, size=(9, 7), feedback_safe=True)


def seed_step_tiles(links, *, page, x, y):
    """一层种子递推：整列低高两词各拆一层，输出收缩词与下一轮记账。

    调用方从五层到一层递减 `level`，把输出的 low/high 接回下一步；层号为一即接地相位。
    """
    peel_low = Instance('seed_peel_low', _peel_cell(), {'word': links['low']})
    peel_high = Instance('seed_peel_high', _peel_cell(), {'word': links['high']})
    compare = Instance('seed_compare', _compare_cell(), {
        'low_current': 'seed_peel_low.current', 'high_current': 'seed_peel_high.current',
        'low_below': 'seed_peel_low.below', 'high_below': 'seed_peel_high.below',
        'level': links['level'],
    })
    columns = []
    for name, offset in (('low', 0), ('high', 18)):
        below = Instance(f'seed_below_{name}', _support_below_cell(), {
            'below': f'seed_peel_{name}.below', 'linked': 'seed_compare.linked', 'ground': 'seed_compare.ground',
        })
        witness = Instance(f'seed_witness_{name}', _witness_cell(want_plain=name == 'low'), {
            'current': f'seed_peel_{name}.current', 'usable': f'{below.name}.usable',
        })
        columns.extend(((below, page, x + 22, y + offset), (witness, page, x + 34, y + offset)))
    cover = tuple((Instance(f'seed_cover_{side}', _covered_cell(), {
        'witness': f'seed_witness_{side}.witness', 'height': links[bound], 'level': links['level'],
    }), page, x + 44, y + offset) for side, bound, offset in (('low', 'required', 8), ('high', 'ceiling', 23)))
    supported = 'seed_support.next_supported'
    linked = 'seed_compare.linked'
    support = Instance('seed_support', _support_cell(), {
        'left': 'seed_cover_low.covered', 'right': 'seed_cover_high.covered', 'supported': links['supported'],
    })
    needs = Instance('seed_needs', _needs_cell(), {
        'supported': supported, 'seen': 'seed_compare.seen', 'linked': linked, 'required': links['required'],
    })
    found = Instance('seed_found', _select_cell(), {
        'select': 'seed_witness_low.plain', 'yes': links['level'], 'no': links['candidate'],
    })
    required = Instance('seed_required', _select_cell(), {
        'select': 'seed_needs.value', 'yes': 'seed_found.value', 'no': links['required'],
    })
    next_state = Instance('seed_next', _next_cell(), {
        'linked': linked, 'found': 'seed_found.value', 'supported': supported,
    })
    tiles = ((peel_low, page, x, y + 5), (peel_high, page, x, y + 26),
             (compare, page, x + 9, y + 7), *columns, *cover,
             (support, page, x + 33, y + 31), (needs, page, x + 42, y + 31),
             (found, page, x + 23, y + 42), (required, page, x + 33, y + 42),
             (next_state, page, x + 42, y + 42))
    return tiles, OUTPUTS
