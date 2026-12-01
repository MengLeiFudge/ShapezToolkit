"""向可选的 Rust 寻路器提供板面快照，返回原路由器可复核的路径。"""

from array import array
from ctypes import POINTER, Structure, byref, c_bool, c_int32, c_size_t, c_uint32, c_void_p, memmove, sizeof
from functools import cache, lru_cache
from threading import local
from weakref import finalize

from ...mari.blueprint import DIRECTIONS
from ._native_library import native_library

_BLOCKED, _OWN, _OTHER, _MULTIPLE, _PAD, _GOAL = (1 << n for n in range(6))
_SOLID = 1 << 18
_MARGIN = 2  # 凹口飞线端点可能在板内坐标的边界外。
_I32 = POINTER(c_int32)
_U32 = POINTER(c_uint32)
_VIAS = (('Backward', 2), ('Forward', 0), ('Left', 3))


class _Request(Structure):
    _fields_ = [('width', c_int32), ('height', c_int32), ('start', c_uint32), ('facing', c_size_t),
                ('budget', c_size_t), ('preferred', c_int32), ('flywire', c_bool), ('heuristic', c_bool)]


@cache
def _load(library):
    if not hasattr(library, 'shapez_route_v1'):
        return None
    route = library.shapez_route_v1
    args = (POINTER(_Request), _U32, _U32, _U32, _I32)
    route.argtypes = args
    route.restype = c_size_t
    if not hasattr(library, 'shapez_route_workspace'):
        return route, None, None
    route = library.shapez_route_workspace
    route.argtypes = (c_void_p, *args)
    route.restype = c_size_t
    new, free = library.shapez_router_new, library.shapez_router_free
    new.argtypes, new.restype = (c_size_t,), c_void_p
    free.argtypes, free.restype = (c_void_p,), None
    return route, new, free


def configured_router(board):
    if board.ground is not None and getattr(board, 'route_budget', None) is not None:
        library = native_library()
        if _load(library):
            return library
    return None


@lru_cache(maxsize=32)
def _ground(ground, ox, oy):
    width = max(x for x, _ in ground) - ox + 1 + 2 * _MARGIN
    height = max(y for _, y in ground) - oy + 1 + 2 * _MARGIN
    cells = array('I', [_BLOCKED]) * (width * height * 3)
    for x, y in ground:
        index = ((y - oy + _MARGIN) * width + x - ox + _MARGIN) * 3
        cells[index] = cells[index + 1] = cells[index + 2] = 0
    return width, height, cells


class RouterWorkspace:
    def __init__(self, api, ground):
        self.route, new, free = api
        self.handle = None if new is None else new(len(ground))
        if free is not None:
            finalize(self, free, self.handle)
        self.ground = (c_uint32 * len(ground)).from_buffer(ground)
        self.cells = (c_uint32 * len(ground))()
        self.penalties = (c_uint32 * len(ground))()
        self.penalized = []
        self.output = (c_uint32 * (len(ground) * 3))()

    def restore(self):
        memmove(self.cells, self.ground, sizeof(self.cells))
        for index in self.penalized:
            self.penalties[index] = 0
        self.penalized.clear()

    def search(self, request, bounds):
        args = (byref(request), self.cells, self.penalties, self.output, bounds)
        return self.route(*args) if self.handle is None else self.route(self.handle, *args)


_workspaces = local()


def _create_workspace(library, ground, ox, oy):
    width, height, cells = _ground(ground, ox, oy)
    return width, height, RouterWorkspace(_load(library), cells)


def _workspace(library, ground, ox, oy):
    lookup = getattr(_workspaces, 'lookup', None)
    if lookup is None:
        lookup = lru_cache(maxsize=32)(_create_workspace)
        _workspaces.lookup = lookup
    return lookup(library, ground, ox, oy)


def prepare_search(route, board, net, start, targets, pads, history, preferred, heuristic, endpoints):
    width, height, workspace = _workspace(route, board.ground, board.origin_x, board.origin_y)
    workspace.restore()
    cells = workspace.cells

    def index(site):
        x, y, z = site
        return ((y + _MARGIN) * width + x + _MARGIN) * 3 + z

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
        i = index(p)
        workspace.penalties[i] = cost
        workspace.penalized.append(i)
    for p in targets:
        cells[index(p)] |= _GOAL

    xs, ys, levels = zip(*targets, strict=True)
    bounds = (c_int32 * 6)(min(xs) + _MARGIN, min(ys) + _MARGIN, min(levels),
                           max(xs) + _MARGIN, max(ys) + _MARGIN, max(levels))
    request = _Request(width, height, index(start), 0, board.route_budget,
                       -1 if preferred is None else preferred, endpoints is not None, heuristic)
    return workspace, request, bounds, start


def search(prepared, facing):
    workspace, request, bounds, start = prepared
    request.facing = facing
    size = workspace.search(request, bounds)
    if not size:
        return None
    output = workspace.output

    def site(i):
        y, x = divmod(i // 3, request.width)
        return x - _MARGIN, y - _MARGIN, i % 3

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
