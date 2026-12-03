"""Compile native three-layer lookup arrays directly from production records."""

from itertools import islice, product

from ...mari.blueprint import _kind
from ..circuit import Circuit, constant
from ..compact_audit import _WIRE, _footprint
from .ported_layout import _RoutingBoard
from .ported_pin_catalog import _line
from .stream_pack import Cell


_STRIP_WIDTH = 5
_RECORD_HEIGHT = 2
_LEVELS = 3
_END_ROWS = 4


def lookup_capacity(size):
    """The paired gate rows share two trunk rows and two reserved riser rows."""
    width, height = size
    return width // _STRIP_WIDTH * ((height - _END_ROWS) // _RECORD_HEIGHT) * _LEVELS


def lookup_cell(records, *, size, key_pad, result_pad, result_tap=None):
    """Compile a distinct-key lookup with one key bus and one mutually exclusive output bus.

    ``key_pad`` and ``result_pad`` specify (x, layer) on the north and south faces.
    The key may instead enter on the west face as (row, layer, 'W').
    ``result_tap`` adds a second south pad on the same value bus so a neighbouring
    board can join the bus through the board seam; it is exposed as input ``seam``.
    """
    width, height = size
    if width < _STRIP_WIDTH or width % _STRIP_WIDTH or height < _END_ROWS + _RECORD_HEIGHT:
        raise ValueError('查表元件的宽度须为 5 格的倍数，且须容纳比较行和换层')
    if result_tap == result_pad:
        raise ValueError('查表的合流入口须与结果出口分开')
    capacity = lookup_capacity(size)
    records = tuple(islice(records, capacity + 1))
    if not records or len(records) > capacity:
        raise ValueError(f'查表记录数必须在 1 至 {capacity} 内')
    if len({constant(key) for key, _ in records}) != len(records):
        raise ValueError('查表键的原生编码必须唯一')

    board = _RoutingBoard(foundation='Foundation_3x3')
    board.origin_x = board.origin_y = 0
    board.ground = frozenset(product(range(width), range(height)))
    circuit = Circuit()
    incoming = circuit.add('ConstantSignal', config=constant(None))
    tap = circuit.add('ConstantSignal', config=constant(None)) if result_tap is not None else None
    nodes, outputs = {}, []
    key_net, result_net = range(2)
    rows = (height - _END_ROWS) // _RECORD_HEIGHT
    bottom = height - 1

    def place(kind, site, rotation, *args, config=None):
        ref = circuit.add(kind, *args, config=config)
        x, y, z = site
        board.place(kind, x, y, z, rotation, config)
        nodes[ref.node] = site
        return ref

    def connect(net, start, end):
        if start != end:
            _line(board, net, start, end)

    strip_loads = {}
    for i, (key, result) in enumerate(records):
        layer, slot = divmod(i, rows)
        strip, z = divmod(layer, _LEVELS)
        strip_loads[strip, z] = slot + 1
        x, y = strip * _STRIP_WIDTH, _RECORD_HEIGHT * (slot + 1)
        literal_key = place('ConstantSignal', (x + 3, y, z), 2, config=constant(key))
        literal_result = place('ConstantSignal', (x + 1, y + 1, z), 0, config=constant(result))
        equal = place('LogicGateCompare', (x + 2, y, z), 1, literal_key, incoming, config='AQ==')
        outputs.append(place('LogicGateIf', (x + 2, y + 1, z), 0, literal_result, equal))
        connect(key_net, (x, y, z), (x + 1, y, z))
        board.wire((x + 1, y, z), key_net, 0)
        connect(result_net, (x + 3, y + 1, z), (x + 4, y + 1, z))
        board.wire((x + 3, y + 1, z), result_net, 2)

    for (strip, z), count in strip_loads.items():
        x = strip * _STRIP_WIDTH
        connect(key_net, (x, 0, z), (x, _RECORD_HEIGHT * count, z))
        connect(result_net, (x + 4, 3, z), (x + 4, bottom, z))

    key_x, key_level, *key_side = key_pad
    if key_side:
        if key_side != ['W'] or key_x > _RECORD_HEIGHT * strip_loads.get((0, key_level), -1):
            raise ValueError('西侧键口须落在第一条实用键干线上')
        key_port = 0, key_x, key_level, 2
    else:
        key_port = key_x, 0, key_level, 3
    result_x, result_level = result_pad
    pads = {'key': key_port, 'value': (result_x, bottom, result_level, 1)}
    extra = ()
    if result_tap is not None:
        tap_x, tap_level = result_tap
        pads['seam'] = tap_x, bottom, tap_level, 1
        extra = ((tap_x, tap_level),)
    levels = {z for _, z in strip_loads}
    if (key_level not in levels or result_level not in levels or not 0 <= key_port[0] < width
            or not 0 <= key_port[1] < height or not 0 <= result_x < width
            or any(level not in levels or not 0 <= x < width for x, level in extra)):
        raise ValueError('查表口必须在已使用的建筑层和元件边缘上')

    def trunk(net, y, pad, branch, extra=()):
        risers = {lo: 1 + lo for lo in range(max(levels))}
        for z in sorted(levels):
            taps = [strip * _STRIP_WIDTH + branch for strip, level in strip_loads if level == z]
            taps.extend(x for lo, x in risers.items() if lo <= z <= lo + 1)
            if pad[1:3] == (y, z):
                taps.append(pad[0])
            taps.extend(x for x, level in extra if level == z)
            connect(net, (min(taps), y, z), (max(taps), y, z))
        side = 1 if y == 0 else 3
        dy = 1 if y == 0 else -1
        for low, x in risers.items():
            board.place('WireDefault1UpBackward', x, y + dy, low, side, height=2)
            board.wire((x, y, low), net, side)
            board.wire((x, y, low + 1), net, side)
        board.wire(pad[:3], net, pad[3])

    trunk(key_net, 0, pads['key'], 0)
    trunk(result_net, bottom, pads['value'], _STRIP_WIDTH - 1, extra)
    if result_tap is not None:
        x, y, z, side = pads['seam']
        board.wire((x, y, z), result_net, side)
    if len(outputs) > 1:
        circuit.aliases.append(tuple(outputs))
    entries = tuple(board.finish()['Entries'][0]['B']['Entries'])
    inputs = {'key': incoming} if tap is None else {'key': incoming, 'seam': tap}
    return Cell(circuit, size, entries, nodes, inputs, {'value': outputs[0]}, pads)


def cell_metrics(cell):
    """Measure entries and occupied cells, including the height of each riser."""
    levels = [0] * _LEVELS
    wire = 0
    for entry in cell.entries:
        kind = _kind(entry)
        footprint = _footprint(entry, kind)
        if footprint is None:
            raise ValueError(f'元件包含未知占格的建筑 {kind}')
        wire += len(footprint) if kind in _WIRE else 0
        for _, _, z in footprint:
            levels[z] += 1
    w, h = cell.size
    used = sum(levels)
    return {'size': [w, h, _LEVELS], 'entries': len(cell.entries), 'devices': len(cell.nodes),
            'density': used / (w * h * _LEVELS), 'layers': [count / (w * h) for count in levels],
            'wire_share': wire / used}
