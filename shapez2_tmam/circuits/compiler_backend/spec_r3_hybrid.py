"""One oriented quadrant of the noncrystalline Hybrid delta for R3."""

from ...synthesis.physics import EMPTY, PIN, Rules, Shape
from ..circuit import Circuit, constant
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_pack import compile_cell


PORTS = ('hybrid_target', 'hybrid_prefix')


def place_hybrid_corner(stencil, circuit, inputs):
    """Route a single q0 Hybrid slice on the middle layer of a 7×6 bus cell.

    The prefix is a subset of the original row and retains its crystals.
    Scan the other quadrants by rotating the two original rows together.
    """
    raw, prefix = (inputs[name] for name in PORTS)
    board = stencil.board
    z = 1

    def gate(kind, x, y, rotation, *args, config=None):
        ref = circuit.add(kind, *args, config=config)
        stencil.gate(circuit, ref.node, (x, y, z), rotation)
        return ref

    stencil.pad('hybrid_target', raw.node, (0, 3, z), 2)
    board.wire((0, 3, z), raw.node, 0)
    right = gate('VirtualHalfCutter', 1, 3, 0, raw)
    turned = gate('VirtualRotator', 2, 3, 0, right)
    corner = gate('VirtualHalfCutter', 3, 3, 0, turned)
    original = gate('VirtualRotatorCCW', 4, 3, 0, corner)

    stencil.pad('hybrid_prefix', prefix.node, (6, 0, z), 0)
    stencil.trace(prefix.node, (6, 0, z), (0, 0, z), (0, 1, z), (2, 1, z))
    board.wire((2, 1, z), prefix.node, 0)
    retained = gate('VirtualAnalyzer', 3, 1, 0, prefix)
    stencil.trace(retained.node, (4, 1, z), (4, 2, z))
    board.wire((4, 1, z), retained.node, 2)
    board.wire((4, 2, z), retained.node, 0)
    empty = gate('ConstantSignal', 6, 2, 2, config=constant(None))
    missing = gate('LogicGateCompare', 5, 2, 1, empty, retained, config='AQ==')
    output = gate('LogicGateIf', 5, 3, 0, original, missing)
    stencil.pad('hybrid_corner', output.node, (6, 3, z), 0)
    board.wire((6, 3, z), output.node, 2)
    return output


def hybrid_corner_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, PORTS)
    stencil = BusStencil((7, 6))
    value = place_hybrid_corner(stencil, circuit, inputs)
    return stencil.finish(circuit, inputs, {'hybrid_corner': value})


def verify_hybrid_corner():
    """Check the algebra on every one-layer material pattern and legal prefix subset."""
    from itertools import product

    from ...mari.shapes import Shape as NativeShape, analyze, cut, rotate

    rules = Rules(4, 5)
    count = 0
    for row in product((EMPTY, 'Cg', PIN, 'cr'), repeat=4):
        raw = rules.fold({(0, q): item for q, item in enumerate(row) if item != EMPTY})
        if raw is None:
            continue
        native = NativeShape.from_key(raw.to_key(), max_layers=5)
        right = cut(native, max_layers=5)[1]
        turned = rotate(right) if right is not None else None
        corner = cut(turned, max_layers=5)[1] if turned is not None else None
        original = rotate(corner, -1) if corner is not None else None
        for keep in product(*(range(1, 2) if item.startswith('c') else range(2) for item in row)):
            prefix = tuple(item if take else EMPTY for item, take in zip(row, keep, strict=True))
            held = analyze(NativeShape.from_key(Shape((prefix,)).to_key(), max_layers=5))[0] if any(
                item != EMPTY for item in prefix) else None
            actual = original if held is None else None
            expected = row[0] if not keep[0] else EMPTY
            expected_key = None if expected == EMPTY else expected + '------'
            if (actual.to_key() if actual is not None else None) != expected_key:
                raise ValueError(f'Hybrid 单角切片对账失败：{row}，{keep}')
            count += 1
    return {'checked_target_prefix_pairs': count, 'differences': 0}


def hybrid_merge_cell(*, compact=False):
    """将当前 q0 差分并回累积单层，再转到下一象限的坐标系。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('previous', 'corner'))
    previous, corner = inputs.values()
    # 同层角互不占用同一列，叠加后仍为单层。双输入加工器遇空返回空。
    stacked = circuit.add('VirtualStacker', previous, corner)
    left = circuit.add('LogicGateIf', previous, circuit.add('LogicGateNot', corner))
    right = circuit.add('LogicGateIf', corner, circuit.add('LogicGateNot', previous))
    circuit.aliases.append((stacked, left, right))
    advanced = circuit.add('VirtualRotator', stacked)
    # 紧排版的角输入与差分切片的右边凹口在同层同行相向。
    facing = {'corner': (3, 1, 'W'), 'next_row': (1, 2, 'N')} if compact else None
    return compile_cell(circuit, inputs, {'next_row': advanced}, size=(5, 5) if compact else (11, 9), facing=facing)
