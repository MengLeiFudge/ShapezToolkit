"""Fixed three-layer input and stability slices for the R3 HalfFive channel."""

from ..circuit import Circuit, Ref, constant
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_pack import Cell


def half_channel_cell(*, check_half=True, east_height=False) -> Cell:
    """Expose one layer peel, one quadrant step and standard-half stability.

    The caller feeds the next remainder and rotated row back on successive
    steps. The cut equality applies to a standard q0/q1 half; column A is a
    separate predicate. Unstack preserves the layer numbers of the remainder.
    """
    circuit = Circuit()
    names = ('remaining', 'row', 'half') if check_half else ('remaining', 'row')
    inputs = _inputs(circuit, names)
    stencil = BusStencil((10, 6))
    board = stencil.board
    east, south, west, north = range(4)

    def entry(name, level):
        value = inputs[name]
        stencil.pad(name, value, (2, 0, level), north)
        stencil.trace(value, (2, 0, level), (2, 1, level))
        board.wire((2, 1, level), value, south)
        return value

    def gate(kind, site, *args, config=None):
        value = circuit.add(kind, *args, config=config)
        stencil.gate(circuit, value.node, site, rotation=1)
        return value

    def exit_port(name, value, start, gate_side, end, side, *bends):
        board.wire(start, value, gate_side)
        stencil.trace(value, start, *bends, end)
        stencil.pad(name, value, end, side)

    source = entry('remaining', 0)
    peeled = gate('VirtualUnstacker', (2, 2, 0), source)
    top = Ref(peeled.node, 1)
    exit_port('remainder', peeled, (2, 3, 0), north, (3, 0, 0), north, (3, 3, 0))
    exit_port('top', top, (3, 2, 0), west, (5, 0, 0), north, (5, 2, 0))

    # 计高支路填满空位，反复拆层时不会跳过原色支路中的空层。
    stencil.trace(source, (2, 1, 0), (7, 1, 0))
    board.wire((7, 1, 0), source, south)
    red = circuit.add('ConstantSignal', config=constant('color:r'))
    stencil.gate(circuit, red.node, (8, 2, 0), rotation=2)
    filled = gate('VirtualCrystalGenerator', (7, 2, 0), source, red)
    if east_height:
        exit_port('height_seed', filled, (7, 3, 0), north, (9, 3, 0), east)
    else:
        exit_port('height_seed', filled, (7, 3, 0), north, (4, 0, 0), north, (4, 3, 0))

    row = entry('row', 1)
    stencil.trace(row, (2, 1, 1), (5, 1, 1))
    board.wire((5, 1, 1), row, south)
    rotated = gate('VirtualRotator', (2, 2, 1), row)
    material = gate('VirtualAnalyzer', (5, 2, 1), row)
    color = Ref(material.node, 1)
    exit_port('rotated', rotated, (2, 3, 1), north, (3, 0, 1), north, (3, 3, 1))
    exit_port('material', material, (5, 3, 1), north, (4, 0, 1), north, (5, 4, 1), (4, 4, 1))
    exit_port('color', color, (6, 2, 1), west, (5, 0, 1), north, (6, 0, 1))

    outputs = {'remainder': peeled, 'top': top, 'height_seed': filled, 'rotated': rotated,
               'material': material, 'color': color}
    if check_half:
        half = entry('half', 2)
        cut = gate('VirtualHalfCutter', (2, 2, 2), half)
        stencil.trace(half, (2, 1, 2), (1, 1, 2), (1, 4, 2), (2, 4, 2))
        board.wire((2, 4, 2), half, east)
        board.wire((2, 3, 2), cut, north)
        stencil.trace(cut, (2, 3, 2), (4, 3, 2), (4, 4, 2))
        board.wire((4, 4, 2), cut, west)
        stable = gate('LogicGateCompare', (3, 4, 2), cut, half, config='AQ==')
        exit_port('stable', stable, (3, 5, 2), north, (5, 0, 2), north, (5, 5, 2))
        outputs['stable'] = stable
    return stencil.finish(circuit, inputs, outputs)


def half_result_cell() -> Cell:
    """Combine both column verdicts with native stability of a standard half."""
    circuit = Circuit()
    inputs = _inputs(circuit, ('half', 'column_a', 'other_column_a'))
    half, own, other = inputs.values()
    stencil = BusStencil((4, 8))
    board = stencil.board
    east, south, west, north = range(4)

    def gate(kind, site, rotation, *args, config=None):
        ref = circuit.add(kind, *args, config=config)
        stencil.gate(circuit, ref.node, site, rotation)
        return ref

    stencil.pad('half', half, (1, 0, 0), north)
    stencil.trace(half, (1, 0, 0), (1, 1, 0))
    board.wire((1, 1, 0), half, south)
    cutter = gate('VirtualHalfCutter', (1, 2, 0), 1, half)
    stencil.trace(half, (1, 1, 0), (0, 1, 0), (0, 4, 0))
    board.wire((0, 4, 0), half, east)
    board.wire((1, 3, 0), cutter, north)
    stencil.trace(cutter, (1, 3, 0), (2, 3, 0), (2, 4, 0))
    board.wire((2, 4, 0), cutter, west)
    stable = gate('LogicGateCompare', (1, 4, 0), 1, cutter, half, config='AQ==')
    stencil.via(1, 6, 0, south)
    board.wire((1, 5, 0), stable, north)
    board.wire((1, 5, 0), stable, south)
    board.wire((1, 5, 1), stable, south)
    board.wire((1, 5, 1), stable, east)

    stencil.pad('column_a', own, (3, 5, 1), east)
    board.wire((3, 5, 1), own, west)
    checked = gate('LogicGateAnd', (2, 5, 1), 1, own, stable)
    board.wire((2, 6, 1), checked, north)
    stencil.trace(checked, (2, 6, 1), (2, 7, 1), (0, 7, 1), (0, 3, 1), (2, 3, 1))
    board.wire((2, 3, 1), checked, north)
    stencil.pad('other_column_a', other, (2, 0, 1), north)
    stencil.trace(other, (2, 0, 1), (2, 1, 1))
    board.wire((2, 1, 1), other, south)
    accepted = gate('LogicGateAnd', (2, 2, 1), 0, other, checked)
    stencil.pad('half_a', accepted, (3, 2, 1), east)
    board.wire((3, 2, 1), accepted, west)
    return stencil.finish(circuit, inputs, {'half_a': accepted})
