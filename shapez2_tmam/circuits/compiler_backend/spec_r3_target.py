"""R3 原始目标解包，逐层保留原色与空层。"""

from functools import cache

from ..circuit import Circuit, Ref, constant
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_pack import Instance


@cache
def bounded_peel_cell(height, *, row_on_l2=False):
    """输入高度至多为 height。该原层为空时保持原图，供下一层读取。"""
    if not 2 <= height <= 5:
        raise ValueError('解包切片的高度须为 2 至 5')
    circuit = Circuit()
    inputs = _inputs(circuit, ('target',))
    target = inputs['target']
    stencil = BusStencil((8, 9))
    board = stencil.board
    east, south, west, north = range(4)

    def gate(kind, site, rotation, *args, config=None):
        value = circuit.add(kind, *args, config=config)
        stencil.gate(circuit, value.node, site, rotation)
        return value

    # L1 在副本上测高，L0 拆原色行。空原层由直通支路保留原目标。
    stencil.pad('target', target, (0, 4, 0), west)
    stencil.trace(target, (0, 4, 0), (1, 4, 0), (1, 8, 0), (3, 8, 0))
    board.wire((1, 4, 0), target, east)
    board.wire((3, 8, 0), target, east)
    stencil.via(0, 5, 0, south)
    for level in (0, 1):
        board.wire((0, 4, level), target, south)
    stencil.trace(target, (0, 4, 1), (0, 0, 1), (1, 0, 1))
    board.wire((1, 0, 1), target, south)
    color = gate('ConstantSignal', (2, 1, 1), west, config=constant('color:r'))
    witness = gate('VirtualCrystalGenerator', (1, 1, 1), south, target, color)
    for y in range(2, height + 1):
        witness = gate('VirtualUnstacker', (1, y, 1), south, witness)
    board.wire((1, height + 1, 1), witness, north)
    stencil.trace(witness, (1, height + 1, 1), (3, height + 1, 1), (3, 2, 1))
    stencil.trace(witness, (3, 3, 1), (6, 3, 1))
    stencil.trace(witness, (4, 3, 1), (4, 5, 1))
    for x, y, direction, pad in ((3, 1, north, (3, 2)), (6, 2, north, (6, 3)), (5, 5, east, (4, 5))):
        stencil.via(x, y, 0, direction)
        for level in (0, 1):
            board.wire((*pad, level), witness, direction)
    board.wire((3, 2, 0), witness, east)
    board.wire((6, 3, 0), witness, south)
    board.wire((4, 5, 0), witness, south)

    peeled = gate('VirtualUnstacker', (2, 4, 0), east, target)
    top = Ref(peeled.node, 1)
    board.wire((2, 3, 0), top, south)
    stencil.trace(top, (2, 3, 0), (4, 3, 0))
    board.wire((4, 3, 0), top, north)
    row = gate('LogicGateIf', (4, 2, 0), north, top, witness)
    board.wire((4, 1, 0), row, south)
    if row_on_l2:
        board.wire((4, 1, 0), row, north)
        board.place('WireDefault2UpLeft', 4, 0, 0, north, height=3)
        board.wire((3, 0, 2), row, east)
        stencil.trace(row, (3, 0, 2), (0, 0, 2))
        stencil.pad('row', row, (0, 0, 2), west)
    else:
        stencil.trace(row, (4, 1, 0), (4, 0, 0))
        stencil.pad('row', row, (4, 0, 0), north)
    board.wire((3, 4, 0), peeled, west)
    stencil.trace(peeled, (3, 4, 0), (5, 4, 0))
    board.wire((5, 4, 0), peeled, east)
    remaining = gate('LogicGateIf', (6, 4, 0), east, peeled, witness)
    missing = gate('LogicGateNot', (4, 6, 0), south, witness)
    board.wire((4, 7, 0), missing, north)
    board.wire((4, 7, 0), missing, south)
    bypass = gate('LogicGateIf', (4, 8, 0), east, target, missing)
    circuit.aliases.append((remaining, bypass))
    board.wire((5, 8, 0), remaining, west)
    stencil.trace(remaining, (5, 8, 0), (7, 8, 0), (7, 4, 0))
    board.wire((7, 4, 0), remaining, west)
    stencil.pad('remaining', remaining, (7, 4, 0), east)
    return stencil.finish(circuit, inputs, {'row': row, 'remaining': remaining})


def target_row_tiles(*, beside_bank=False):
    """五层自顶向下解包，底层直接取最后一份原图余量。"""
    positions = ((39, 24), (48, 24), (47, 14), (56, 14)) if beside_bank else (
        (31, 1), (42, 1), (51, 1), (31, 11))
    tiles = []
    target = 'target'
    for height, (x, y) in zip(range(5, 1, -1), positions, strict=True):
        name = f'peel{height - 1}'
        cell = bounded_peel_cell(height, row_on_l2=beside_bank and height == 3)
        tiles.append((Instance(name, cell, {'target': target}), 0, x, y))
        target = f'{name}.remaining'
    rows = {'row0': target} | {f'row{z}': f'peel{z}.row' for z in range(1, 5)}
    return tuple(tiles), rows
