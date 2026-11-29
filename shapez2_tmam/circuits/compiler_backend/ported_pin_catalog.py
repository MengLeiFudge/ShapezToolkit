"""单列 Pin 候选的有线查表与原生材料字还原。"""

from itertools import product

from ...mari.blueprint import DIRECTIONS
from ...synthesis.inverse import pin_column_at
from ...synthesis.physics import Rules
from ..circuit import Literal, Ref, constant
from ..corner_program import CornerProgram
from ..foundations import platform_ground, platform_interior
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _choose, _eq, _gate, _lt, _model, _rotate, _split
from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_kg_support import _board, _place
from .ported_layout import Notch, _RoutingBoard, _RX, _TX, _edge

_RULES = Rules()
_MATERIALS = ('--', 'Cu', 'P-', 'cr')
_PARTS = 'CRSW'
_COLORS = 'urgb'
_SLOTS = range(20)
_PAGE_SIZE = 10
_ROWS = (3, 5, 7, 10, 13, 15)
_FOUNDATION = 'Foundation_1x1'


def _word(column):
    return _RULES.parse(':'.join(_PARTS[_MATERIALS.index(cell)] + 'u------' for cell in column))


def _pack(columns):
    # 两个象限存一个候选，形状类型与颜色各记一层材料。
    pairs = [''.join(_PARTS[_MATERIALS.index(a)] + _COLORS[_MATERIALS.index(b)]
                     for a, b in zip(col[::2], col[1::2], strict=True)) for col in columns]
    rows = [''.join(pairs[i:i + 2]).ljust(8, '-') for i in range(0, len(pairs), 2)]
    return _RULES.parse(':'.join(reversed(rows)))


def _records():
    """合法槽按旧顺序压紧。五层够放十项，第二页用转过半圈的材料字区分。"""
    for target in product(_MATERIALS, repeat=5):
        columns = tuple(col for slot in _SLOTS if (col := pin_column_at(target, slot)) is not None)
        if columns:
            key = _word(target)
            yield key, _pack(columns[:_PAGE_SIZE])
            if len(columns) > _PAGE_SIZE:
                yield _RULES.rotate(key, 2), _pack(columns[_PAGE_SIZE:])


def _line(board, net, start, end):
    x, y, level = start
    a, b, _ = end
    direction = DIRECTIONS.index(((a > x) - (a < x), (b > y) - (b < y)))
    dx, dy = DIRECTIONS[direction]
    while (x, y) != (a, b):
        board.wire((x, y, level), net, direction)
        x, y = x + dx, y + dy
        board.wire((x, y, level), net, (direction + 2) % 4)


def _tile(records, *, first=False, last=False):
    """三层各有六组比较和选择，分别挂在材料字主干和互斥结果主干上。"""
    word, page = range(2)
    board = _RoutingBoard(foundation=_FOUNDATION)
    board.ground = platform_interior(_FOUNDATION)
    board.origin_x = board.origin_y = 0
    ground = platform_ground(_FOUNDATION)
    inputs = {'word': Notch(2, 8, 0, 'W')}
    outputs = {'page': Notch(17, 11, 2, 'E')}
    if not first:
        inputs['page'] = Notch(2, 11, 2, 'W')
    if not last:
        outputs['word'] = Notch(17, 8, 0, 'E')
    pads = {(kind, name): _edge(board, kind, notch, word if name == 'word' else page, ground)
            for kind, ports in ((_RX, inputs), (_TX, outputs)) for name, notch in ports.items()}

    for z in range(3):
        _line(board, word, (4, 3, z), (4, 15, z))
        _line(board, page, (8, 4, z), (8, 16, z))
    for level, row in enumerate((6, 9)):
        board.place('WireDefault1UpBackward', 3, row, level, 2, height=2)
        board.place('WireDefault1UpBackward', 9, row, level, 0, height=2)
        for z in (level, level + 1):
            board.wire((4, row, z), word, 2)
            board.wire((8, row, z), page, 0)
    for i, (key, result) in enumerate(records):
        z, slot = divmod(i, len(_ROWS))
        y = _ROWS[slot]
        board.place('LogicGateCompare', 6, y, z, 1, 'AQ==')
        board.place('ConstantSignal', 7, y, z, 2, constant(key))
        board.place('ConstantSignal', 5, y + 1, z, 0, constant(result))
        board.place('LogicGateIf', 6, y + 1, z)
        _line(board, word, (4, y, z), (5, y, z))
        board.wire((5, y, z), word, 0)
        _line(board, page, (7, y + 1, z), (8, y + 1, z))
        board.wire((7, y + 1, z), page, 2)

    _line(board, word, pads[_RX, 'word'], (4, 8, 0))
    if not last:
        _line(board, word, (4, 12, 0), (16, 12, 0))
        _line(board, word, (16, 12, 0), pads[_TX, 'word'])
    _line(board, page, (8, 11, 2), pads[_TX, 'page'])
    if not first:
        _line(board, page, pads[_RX, 'page'], (3, 12, 2))
        _line(board, page, (3, 12, 2), (8, 12, 2))
    return _board({'V': 1137, 'BP': board.finish()}, {
        side: {name: {'X': p.x, 'Y': p.y, 'L': p.level, 'R': p.rotation(side == 'inputs')}
               for name, p in ports.items()} for side, ports in (('inputs', inputs), ('outputs', outputs))})


def _turn(side, first):
    x = 2 if side == 'W' else 17
    y = 8 if first != (side == 'E') else 11
    edge = {'word': Notch(x, y, 0, side), 'page': Notch(x, 19 - y, 2, side)}
    middle = {'word': Notch(8, 17 if first else 2, 0, 'S' if first else 'N'),
              'page': Notch(11, 17 if first else 2, 2, 'S' if first else 'N')}
    return _board(*_wire_corridor(_FOUNDATION, {'word': 'word', 'page': 'page'},
                                  edge if first else middle, middle if first else edge))


def build_table():
    """按两路信号逐板对接候选页，只公开带页标记的材料字和选中的页。"""
    records = tuple(_records())
    capacity = 3 * len(_ROWS)
    count = (len(records) + capacity - 1) // capacity
    groups = [records[i * len(records) // count:(i + 1) * len(records) // count] for i in range(count)]
    width = 4
    parts, links = {}, []
    previous = None
    for i, group in enumerate(groups):
        row, column = divmod(i, width)
        leftward = bool(row % 2)
        if not column and i:
            side, x = ('W', width) if leftward else ('E', -1)
            for first in (True, False):
                turn = f'turn{row}-{first}'
                parts[turn] = (*_turn(side, first), (x, row - int(first)))
                links.extend((previous, name, turn, name) for name in ('word', 'page'))
                previous = turn
        name = f'rows{i}'
        x = width - 1 - column if leftward else column
        parts[name] = (*orient(_tile(group, first=not i, last=i + 1 == len(groups)), 2 * leftward), (x, row))
        if previous is not None:
            links.extend((previous, port, name, port) for port in ('word', 'page'))
        previous = name
    bp, report = join_components(parts, links)
    report['inputs'] = {'word': report['inputs']['rows0_word']}
    report['outputs'] = {'page': report['outputs'][f'{previous}_page']}
    return bp, report


def tag_word(circuit, word, rank):
    return _choose(circuit, _lt(circuit, rank, Literal(_PAGE_SIZE)), word, _rotate(circuit, word, 2))


def peel_model(layer, *, first, last):
    def select(c, p):
        rest, row = _split(c, p['page'])
        n = CornerProgram(c)
        start = 2 * layer
        indices = (start, start + 10, start + 1, start + 11)
        match = tuple(_eq(c, p['rank'], Literal(i)) for i in indices)
        even = n.or_(match[0], match[1])
        odd = n.or_(match[2], match[3])
        branches = (_gate(c, 'If', row, even), _gate(c, 'If', _rotate(c, row, 2), odd))
        increment = tuple(_gate(c, 'If', Literal(i + 1), bit) for i, bit in zip(indices, match, strict=True))
        if not first:
            branches += (_gate(c, 'If', p['selected'], Literal(1)),)
            increment += (_gate(c, 'If', p['next'], Literal(1)),)
        c.aliases.extend((branches, increment))
        return {'selected': branches[0], 'next': increment[0]} | ({} if last else {'page': rest, 'rank': p['rank']})
    return _model(('page', 'rank') + (() if first else ('selected', 'next')), select)


def build_unpack():
    def unpack(c, p):
        pairs = []
        for q in range(2):
            marker = c.add('VirtualAnalyzer', _rotate(c, p['selected'], q))
            color = Ref(marker.node, 1)
            branches = tuple(_gate(c, 'If', Literal(_RULES.parse(part + 'u------')),
                                   _eq(c, color, Literal(f'color:{hue}')))
                             for part, hue in zip(_PARTS, _COLORS, strict=True))
            c.aliases.append(branches)
            pairs.append(c.add('VirtualStacker', marker, branches[0]))
        col = c.add('VirtualStacker', *pairs)
        return {'col': col, 'found': c.add('LogicGateCompare', col, Literal(None), config='Bg==')}
    model = _model(('selected',), unpack)
    model.lane_nets = (model.outputs['col'],)
    return _place(model, {'selected': (8, 0)}, {'col': (8, 0), 'found': (9, 0)}, width=2, stride=4, front=4, aligned=False,
                  lanes=((4, 2), (6, 1), (10, 0), (11, 2)))
