"""R3 固定层列词的材料编码和追加切片。"""

from ...synthesis.physics import PIN, Rules
from ..circuit import Circuit
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_dense_cells import lookup_cell


def marker_cell():
    """把 Analyze 材料输出换成 Cu/Ru/Su/Wu，空角也追加一层。"""
    parse = Rules().parse
    records = ((None, 'Cu'), ('Cu', 'Ru'), ('Ru', 'Ru'), ('Su', 'Ru'), ('Wu', 'Ru'),
               (PIN, 'Su'), ('cu', 'Wu'))
    return lookup_cell(((None if raw is None else parse(raw + '------'), parse(marker + '------'))
                        for raw, marker in records), size=(5, 10), key_pad=(2, 0), result_pad=(2, 0))


def append_marker_cell():
    """追加一层，首层由旁路送出，因为叠加器要求两个非空操作数。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('previous', 'marker', 'new_column'))
    previous, marker, new_column = inputs.values()
    stencil = BusStencil((7, 5))
    board = stencil.board
    word = circuit.add('VirtualStacker', previous, marker)
    first = circuit.add('LogicGateIf', marker, new_column)
    circuit.aliases.append((word, first))
    stencil.gate(circuit, word.node, (2, 2, 0))
    stencil.gate(circuit, first.node, (4, 3, 0), rotation=1)
    stencil.pad('previous', previous, (0, 2, 0), 2)
    stencil.trace(previous, (0, 2, 0), (1, 2, 0))
    board.wire((1, 2, 0), previous, 0)
    stencil.pad('marker', marker, (2, 0, 0), 3)
    stencil.trace(marker, (2, 0, 0), (2, 1, 0), (4, 1, 0), (4, 2, 0))
    board.wire((2, 1, 0), marker, 1)
    board.wire((4, 2, 0), marker, 1)
    stencil.pad('new_column', new_column, (6, 3, 0), 0)
    stencil.trace(new_column, (6, 3, 0), (5, 3, 0))
    board.wire((5, 3, 0), new_column, 2)
    board.wire((3, 2, 0), word, 2)
    stencil.trace(word, (3, 2, 0), (3, 4, 0), (6, 4, 0))
    board.wire((4, 4, 0), word, 3)
    stencil.pad('word', word, (6, 4, 0), 0)
    return stencil.finish(circuit, inputs, {'word': word})
