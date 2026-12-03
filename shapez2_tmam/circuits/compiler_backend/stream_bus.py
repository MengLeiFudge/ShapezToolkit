"""原生三层元件的直线、换层和边口。"""

from itertools import product

from ...mari.blueprint import _kind

from ..compact_audit import _footprint
from .ported_layout import _RoutingBoard
from .ported_pin_catalog import _line
from .stream_pack import Cell


class BusStencil:
    """将固定坐标的元件图物化。每条总线只由调用方指定的直线和转折构成。"""

    def __init__(self, size):
        self.size = size
        self.board = _RoutingBoard(foundation='Foundation_3x3')
        self.board.origin_x = self.board.origin_y = 0
        width, height = size
        self.ground = frozenset(product(range(width), range(height)))
        self.board.ground = self.ground
        self.pads = {}
        self.nodes = {}

    def trace(self, net, *points):
        for start, end in zip(points, points[1:]):
            if start != end:
                _line(self.board, net, start, end)

    def pad(self, name, net, site, side):
        self.board.wire(site, net, side)
        self.pads[name] = (*site, side)

    def gate(self, circuit, node, site, rotation=0):
        gate = circuit.gates[node]
        x, y, level = site
        self.board.place(gate.kind, x, y, level, rotation, gate.config)
        self.nodes[node] = site

    def via(self, x, y, level, turn):
        self.board.place('WireDefault1UpBackward', x, y, level, turn, height=2)

    def finish(self, circuit, inputs, outputs, *, feedback=None):
        entries = tuple(self.board.finish()['Entries'][0]['B']['Entries'])
        occupied = set()
        for entry in entries:
            footprint = _footprint(entry, _kind(entry))
            if footprint is None or any((x, y) not in self.ground or not 0 <= z < 3 or (x, y, z) in occupied
                                        for x, y, z in footprint):
                raise ValueError(f'总线元件在 {entry["X"], entry["Y"], entry["L"]} 重叠或越界')
            occupied.update(footprint)
        return Cell(circuit, self.size, entries, self.nodes, inputs, outputs, self.pads, feedback or {})
