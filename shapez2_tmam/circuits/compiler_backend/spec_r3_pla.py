"""Three-layer native PLA for the R3 two-pin guard."""

from collections import defaultdict
from itertools import product

from ...synthesis.physics import EMPTY, Shape
from ..circuit import Circuit, constant
from .spec_r3_guard import DOUBLE_CUBES
from .spec_r3_hybrid import PORTS as HYBRID_PORTS, place_hybrid_corner
from .stream_bus import BusStencil

_WORD_MARKERS = ('Cu', 'Ru', 'Su', 'Wu')
_WORD_MASK = 1023


def _word_pairs():
    """Factor the 48 products by their identical right-hand disjunctions."""
    by_left = defaultdict(set)
    for value, mask in DOUBLE_CUBES:
        product_terms = tuple((value >> shift & _WORD_MASK, mask >> shift & _WORD_MASK)
                              for shift in range(0, 40, 10))
        by_left[product_terms[:2]].add(product_terms[2:])
    by_right = defaultdict(list)
    for left, right in by_left.items():
        by_right[tuple(sorted(right))].append(left)
    return tuple((tuple(sorted(left)), right) for right, left in by_right.items())


def _expand(terms):
    words = set()
    for pair in terms:
        matches = [tuple(word for word in range(_WORD_MASK + 1) if word & mask == value)
                   for value, mask in pair]
        words.update(product(*matches))
    return sorted(words)


def pair_key(first, second):
    """Encode two normalized five-layer words in opposite quadrants of one signal."""
    return Shape(tuple((_WORD_MARKERS[first >> shift & 3], EMPTY, _WORD_MARKERS[second >> shift & 3], EMPTY)
                       for shift in range(0, 10, 2)))


def guard_cell(*, key_x=None):
    """Compare opposite-quadrant pairs on L0/L2 and join the four products on L1."""
    groups = tuple(tuple(_expand(terms) for terms in pair) for pair in _word_pairs())
    end = 2 * max(len(words) for pair in groups for words in pair) + 1
    stencil = BusStencil((5 * len(groups), end + 5))
    board = stencil.board
    circuit = Circuit()
    inputs = {name: circuit.add('ConstantSignal', config=constant(None)) for name in ('left', 'right')}
    products = []

    def gate(kind, x, y, level, rotation, *args, config=None):
        ref = circuit.add(kind, *args, config=config)
        stencil.gate(circuit, ref.node, (x, y, level), rotation)
        return ref

    def bank(x, level, incoming, words, last):
        active = []
        for slot, (first, second) in enumerate(words, 1):
            row = 2 * slot
            key = gate('ConstantSignal', x + 3, row, level, 2, config=constant(pair_key(first, second)))
            one = gate('ConstantSignal', x + 1, row + 1, level, 0, config=constant(1))
            equal = gate('LogicGateCompare', x + 2, row, level, 1, key, incoming, config='AQ==')
            active.append(gate('LogicGateIf', x + 2, row + 1, level, 0, one, equal))
            stencil.trace(incoming.node, (x, row, level), (x + 1, row, level))
            board.wire((x + 1, row, level), incoming.node, 0)
        circuit.aliases.append(tuple(active))
        net = active[0].node
        for slot in range(1, len(words) + 1):
            row = 2 * slot + 1
            stencil.trace(net, (x + 3, row, level), (x + 4, row, level))
            board.wire((x + 3, row, level), net, 2)
        stencil.trace(incoming.node, (x, 0, level), (x, 2 * len(words), level))
        stencil.trace(net, (x + 4, 3, level), (x + 4, last, level))
        return active[0]

    for group, (left, right) in enumerate(groups):
        x = group * 5
        low = bank(x, 0, inputs['left'], left, end)
        high = bank(x, 2, inputs['right'], right, end + 1)
        stencil.trace(low.node, (x + 4, end, 0), (x, end, 0))
        stencil.via(x, end + 1, 0, 1)
        board.wire((x, end, 0), low.node, 1)
        board.wire((x, end, 1), low.node, 1)
        stencil.trace(low.node, (x, end, 1), (x + 2, end, 1), (x + 2, end + 1, 1))
        board.wire((x + 2, end + 1, 1), low.node, 1)
        stencil.via(x + 4, end + 2, 1, 1)
        board.wire((x + 4, end + 1, 2), high.node, 1)
        board.wire((x + 4, end + 1, 1), high.node, 1)
        stencil.trace(high.node, (x + 4, end + 1, 1), (x + 3, end + 1, 1), (x + 3, end + 2, 1))
        board.wire((x + 3, end + 2, 1), high.node, 2)
        products.append(gate('LogicGateIf', x + 2, end + 2, 1, 1, low, high))
    if key_x is None:
        key_x = stencil.size[0] - 1
    for level, (name, incoming) in zip((0, 2), inputs.items(), strict=True):
        stencil.trace(incoming.node, (0, 0, level), (stencil.size[0] - 1, 0, level))
        stencil.pad(name, incoming.node, (key_x, 0, level), 3)
    circuit.aliases.append(tuple(products))
    result = products[0]
    x = stencil.size[0] - 1
    stencil.trace(result.node, (2, end + 3, 1), (x - 2, end + 3, 1), (x - 2, end + 4, 1))
    board.wire((x - 2, end + 4, 1), result.node, 0)
    for group in range(len(groups)):
        board.wire((5 * group + 2, end + 3, 1), result.node, 3)
    zero = gate('ConstantSignal', x, end + 4, 1, 2, config=constant(0))
    allowed = gate('LogicGateOr', x - 1, end + 4, 1, 3, result, zero)
    stencil.trace(allowed.node, (x - 1, end + 3, 1), (x, end + 3, 1))
    board.wire((x - 1, end + 3, 1), allowed.node, 1)
    stencil.pad('allowed', allowed.node, (x, end + 3, 1), 0)
    return stencil.finish(circuit, inputs, {'allowed': allowed})


def pair_cell(*, north_inputs=False, with_hybrid=False, east_word3=False, north_comb=False):
    """将四列材料词组成两对。北缘梳状布局把第二列入口抬到 L1。"""
    if north_comb and (not north_inputs or with_hybrid):
        raise ValueError('北缘梳状入口需要独立的北向配对切片')
    circuit = Circuit()
    names = tuple(f'word{q}' for q in range(4))
    ports = (*names, *HYBRID_PORTS) if with_hybrid else names
    inputs = {name: circuit.add('ConstantSignal', config=constant(None)) for name in ports}
    outputs = {}
    height = 4 if north_comb else 6
    stencil = BusStencil((7, height))
    for q, level, name in ((0, 0, 'left'), (2, 2, 'right')):
        first, second = (inputs[names[i]] for i in (q, q + 1))
        if north_inputs:
            stencil.pad(names[q], first.node, (0, 0, level), 3)
            stencil.trace(first.node, (0, 0, level), (0, 3, level), (4, 3, level))
        else:
            stencil.pad(names[q], first.node, (0, 4, level), 2)
            stencil.trace(first.node, (0, 4, level), (2, 4, level), (2, 3, level), (4, 3, level))
        stencil.board.wire((4, 3, level), first.node, 0)
        if north_comb and q == 0:
            stencil.via(2, 0, 0, 0)
            stencil.board.wire((1, 0, 0), second.node, 0)
            stencil.board.wire((1, 0, 1), second.node, 0)
            stencil.pad(names[q + 1], second.node, (1, 0, 1), 3)
            stencil.trace(second.node, (1, 0, 0), (1, 1, 0), (2, 1, 0))
        elif east_word3 and q == 2:
            stencil.pad(names[q + 1], second.node, (6, 0, level), 0)
            stencil.trace(second.node, (6, 0, level), (1, 0, level), (1, 1, level), (2, 1, level))
        else:
            stencil.pad(names[q + 1], second.node, (1, 0, level), 3)
            stencil.trace(second.node, (1, 0, level), (1, 1, level), (2, 1, level))
        stencil.board.wire((2, 1, level), second.node, 0)
        clockwise = circuit.add('VirtualRotator', second)
        stencil.gate(circuit, clockwise.node, (3, 1, level))
        opposite = circuit.add('VirtualRotator', clockwise)
        stencil.gate(circuit, opposite.node, (4, 1, level))
        stencil.trace(opposite.node, (5, 1, level), (5, 2, level))
        stencil.board.wire((5, 1, level), opposite.node, 2)
        stencil.board.wire((5, 2, level), opposite.node, 1)
        result = outputs[name] = circuit.add('VirtualStacker', first, opposite)
        stencil.gate(circuit, result.node, (5, 3, level))
        stencil.trace(result.node, (6, 3, level), (6, height - 1, level))
        stencil.board.wire((6, 3, level), result.node, 2)
        stencil.pad(name, result.node, (6, height - 1, level), 1)
    if with_hybrid:
        outputs['hybrid_corner'] = place_hybrid_corner(stencil, circuit, inputs)
    return stencil.finish(circuit, inputs, outputs)


def verify_guard():
    """Check exact cube coverage and the native typed-key encoding on the accepted pairs."""
    from ...mari import shapes
    from ...mari.shapes import Shape as NativeShape

    expected = set()
    for value, mask in DOUBLE_CUBES:
        free = [1 << bit for bit in range(40) if not mask & (1 << bit)]
        expected.update(value | sum(chosen) for chosen in product(*((0, bit) for bit in free)))
    actual = set()
    keys = set()
    groups = _word_pairs()
    for left, right in groups:
        a, b = _expand(left), _expand(right)
        keys.update(a)
        keys.update(b)
        actual.update(x | y << 10 | z << 20 | w << 30 for (x, y), (z, w) in product(a, b))
    if actual != expected:
        raise ValueError('双尾针 PLA 展开与 40 位掩码守卫不一致')

    def word(code):
        return NativeShape.from_key(pair_key(code, 0).to_key(), max_layers=5)

    # 两个标记列每层都有非晶块，旋转后占用不同象限，叠放时保持原层。
    for a, b in sorted(keys):
        low = NativeShape(tuple((r[0], EMPTY, EMPTY, EMPTY) for r in word(a).layers))
        high = NativeShape(tuple((r[0], EMPTY, EMPTY, EMPTY) for r in word(b).layers))
        rotated = shapes.rotate(high, 2)
        result = None if rotated is None else shapes.stack(low, rotated, max_layers=5)
        if result is None or result.to_key() != pair_key(a, b).to_key():
            raise ValueError(f'双尾针 PLA 原生键叠放与查表键不一致：{a}, {b}')
    return {'source_cubes': len(DOUBLE_CUBES), 'factored_products': len(groups),
            'expanded_keys': len(actual), 'checked_pair_keys': len(keys), 'differences': 0}
