"""将板面和器件几何交给本地候选评分，落位与接线继续使用布局器事务。"""

from ctypes import POINTER, Structure, byref, c_bool, c_int32, c_size_t, memmove, sizeof
from functools import cache, lru_cache

from ._native_library import native_library

_I32 = POINTER(c_int32)
_MARGIN = 2


class _Request(Structure):
    _fields_ = [('width', c_size_t), ('height', c_size_t), ('ideal', c_int32 * 3), ('wide', c_bool),
                ('xs', _I32), ('x_count', c_size_t), ('ys', _I32), ('y_count', c_size_t),
                ('low', c_int32), ('high', c_int32), ('turns', c_size_t * 5),
                ('layer_zero', c_bool * 4), ('tracks_count', c_size_t)]


@cache
def _load(library):
    rank = getattr(library, 'shapez_rank_placements', None)
    if rank is not None:
        rank.argtypes = (POINTER(_Request), _I32, _I32, _I32, _I32, POINTER(c_size_t))
        rank.restype = c_size_t
    return rank


def configured_ranker():
    return _load(native_library())


@lru_cache(maxsize=32)
def _ground(ground, ox, oy):
    width = max(x for x, _ in ground) - ox + 1 + 2 * _MARGIN
    height = max(y for _, y in ground) - oy + 1 + 2 * _MARGIN
    grid = (c_int32 * (width * height * 3))(*([-3] * (width * height * 3)))
    for x, y in ground:
        i = ((y - oy + _MARGIN) * width + x - ox + _MARGIN) * 3
        grid[i] = grid[i + 1] = grid[i + 2] = 0
    return width, height, grid


def rank_placements(rank, board, group, geometries, ideal, xs, ys, levels):
    width, height, ground = _ground(board.ground, board.origin_x, board.origin_y)
    grid = type(ground)()
    memmove(grid, ground, sizeof(grid))
    for (x, y, z), wires in board.traces.items():
        if wires:
            x, y = x + _MARGIN, y + _MARGIN
            if 0 <= x < width and 0 <= y < height and 0 <= z < 3:
                index = (y * width + x) * 3 + z
                if grid[index] == 0:
                    grid[index] = next(iter(wires)) if len(wires) == 1 else -1
    for x, y, z in board.occupied:
        x, y = x + _MARGIN, y + _MARGIN
        if 0 <= x < width and 0 <= y < height and 0 <= z < 3:
            grid[(y * width + x) * 3 + z] = -2

    footprint, tracks = [], []
    turns = [0]
    layer_zero = [False] * 4
    for turn in range(4):
        instances = geometries.get(turn)
        if instances and all(item is not None for item in instances):
            for replica, ((_, dy, dz), (grounded, body, pins)) in enumerate(zip(group, instances, strict=True)):
                if grounded:
                    layer_zero[turn] = True
                    if dz != 0:
                        return None
                footprint.extend((x, y + dy, z + dz, 0, 0, 0) for x, y, z in body)
                for (x, y, z), net, *_ in pins:
                    begin = len(tracks)
                    if replica == 0 and net is not None:
                        tracks.extend(board.tracks(net))
                    footprint.append((x, y + dy, z + dz, net or 0, begin, len(tracks)))
        turns.append(len(footprint))
    xs = (c_int32 * len(xs))(*xs)
    ys = (c_int32 * len(ys))(*ys)
    request = _Request(width, height, (c_int32 * 3)(*ideal), board.wide, xs, len(xs), ys, len(ys),
                       levels.start, levels.stop, (c_size_t * 5)(*turns), (c_bool * 4)(*layer_zero), len(tracks))
    cells = (c_int32 * (6 * len(footprint)))(*(v for cell in footprint for v in cell))
    points = (c_int32 * (3 * len(tracks)))(*(v for point in tracks for v in point))
    kept = c_size_t()
    output = (c_int32 * (36 * 7))()
    count = rank(byref(request), grid, cells, points, output, byref(kept))
    ranked = []
    for i in range(kept.value):
        score, align, rotated, x, y, z, turn = output[i * 7:(i + 1) * 7]
        ranked.append(((score, align, bool(rotated)), (x, y, z, turn)))
    return count, ranked
