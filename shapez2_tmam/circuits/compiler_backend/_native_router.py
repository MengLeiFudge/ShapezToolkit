"""向可选的 Rust 寻路器提供板面快照，返回原路由器可复核的路径。"""

from array import array
from ctypes import CDLL, POINTER, Structure, byref, c_bool, c_int32, c_size_t, c_uint32
from functools import cache
from os import environ

from ...mari.blueprint import DIRECTIONS

_BLOCKED, _OWN, _OTHER, _MULTIPLE, _PAD, _GOAL = (1 << n for n in range(6))
_SOLID = 1 << 18
_MARGIN = 2  # 凹口飞线端点可能在板内坐标的边界外。
_ENV = 'SHAPEZ_ROUTER_LIBRARY'
_I32 = POINTER(c_int32)
_U32 = POINTER(c_uint32)
_VIAS = (('Backward', 2), ('Forward', 0), ('Left', 3))


class _Request(Structure):
    _fields_ = [('width', c_int32), ('height', c_int32), ('start', c_uint32), ('facing', c_size_t),
                ('budget', c_size_t), ('preferred', c_int32), ('flywire', c_bool), ('heuristic', c_bool)]


@cache
def _load(path):
    route = CDLL(path).shapez_route_v1
    route.argtypes = (POINTER(_Request), _U32, _U32, _U32, _I32)
    route.restype = c_size_t
    return route


def configured_router(board):
    path = environ.get(_ENV)
    if path and board.ground is not None and getattr(board, 'route_budget', None) is not None:
        return _load(path)
    return None


@cache
def _ground(ground, ox, oy):
    width = max(x for x, _ in ground) - ox + 1 + 2 * _MARGIN
    height = max(y for _, y in ground) - oy + 1 + 2 * _MARGIN
    cells = array('I', [_BLOCKED]) * (width * height * 3)
    for x, y in ground:
        index = ((y - oy + _MARGIN) * width + x - ox + _MARGIN) * 3
        cells[index] = cells[index + 1] = cells[index + 2] = 0
    return width, height, cells


def search(route, board, net, start, targets, pads, history, facing, flywire, preferred, heuristic, endpoints):
    width, height, ground = _ground(board.ground, board.origin_x, board.origin_y)
    cells = ground[:]
    count = len(cells)
    buffer = c_uint32 * count
    penalties = buffer()

    def index(site):
        x, y, z = site
        return ((y + _MARGIN) * width + x + _MARGIN) * 3 + z

    def site(i):
        y, x = divmod(i // 3, width)
        return x - _MARGIN, y - _MARGIN, i % 3

    for p in board.occupied:
        cells[index(p)] |= _BLOCKED | _SOLID
    for p, wires in board.traces.items():
        if wires:
            flags = _OWN if net in wires else _OTHER
            if len(wires) > 1:
                flags = _OWN | _OTHER | _MULTIPLE if net in wires else _OTHER | _MULTIPLE
            elif flags == _OTHER:
                flags |= sum(1 << (6 + direction) for direction in next(iter(wires.values())))
            cells[index(p)] |= flags
    for p in pads:
        cells[index(p)] |= _PAD
    if endpoints is not None:
        for side, kind in ((10, 'WireTransmitterSender'), (14, 'WireTransmitterReceiver')):
            points = endpoints[kind]
            for x, y, z, turn in points:
                cells[index((x, y, z))] |= 1 << (side + turn)
    for p, cost in history.items():
        penalties[index(p)] = cost
    for p in targets:
        cells[index(p)] |= _GOAL

    xs, ys, levels = zip(*targets, strict=True)
    bounds = (c_int32 * 6)(min(xs) + _MARGIN, min(ys) + _MARGIN, min(levels),
                           max(xs) + _MARGIN, max(ys) + _MARGIN, max(levels))
    request = _Request(width, height, index(start), facing, board.route_budget,
                       -1 if preferred is None else preferred, flywire, heuristic)
    output = (c_uint32 * (count * 3))()
    size = route(byref(request), buffer.from_buffer(cells), penalties, output, bounds)
    if not size:
        return None
    previous: dict[tuple, tuple | None] = {start: None}
    for i in range(0, size, 3):
        point, origin, edge = site(output[i]), site(output[i + 1]), output[i + 2]
        direction = edge % 4 if edge < 8 else (edge - 8) // 3
        dx, dy = DIRECTIONS[direction]
        x, y, z = origin
        via = None
        if 4 <= edge < 8:
            via = ((point[0] - dx, point[1] - dy, z), (x + dx, y + dy, z), (direction + 2) % 4)
        elif edge >= 8:
            kind, upper_port = _VIAS[(edge - 8) % 3]
            lo, hi = sorted((z, point[2]))
            entry, exit_ = (2, upper_port) if z == lo else (upper_port, 2)
            rotation = (direction + 2 - entry) % 4
            via = f'WireDefault{hi - lo}Up{kind}', x + dx, y + dy, lo, rotation, hi - lo + 1, (exit_ + rotation) % 4
        previous[point] = origin, direction, via
    return site(output[0]), previous
