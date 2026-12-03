"""R3 四列原层采样的稠密调度表。"""

from .stream_dense_cells import lookup_cell
from .stream_pack import Instance


_SCAN_ROWS = 5
_COLUMN_STEPS = _SCAN_ROWS + 1
_STOP = 4 * _COLUMN_STEPS + 1
_HYBRID_FIRST = _STOP
_HYBRID_STOP = _HYBRID_FIRST + 4


def _lookup(name, records, size, x, y, address):
    cell = lookup_cell(records, size=size, key_pad=(2, 0), result_pad=(2, 0))
    return Instance(name, cell, {'key': address}), 0, x, y


def schedule_tiles(address, *, with_hybrid_loop=False):
    """每列五次追加与一次判定，启用 Hybrid 时随后提交四角差分。"""
    starts = tuple(range(1, _STOP, _COLUMN_STEPS))
    verdicts = tuple(range(_COLUMN_STEPS, _STOP, _COLUMN_STEPS))
    stop = _HYBRID_STOP if with_hybrid_loop else _STOP
    next_steps = ((None, 1), *((s, min(s + 1, stop)) for s in range(1, stop + 1)))
    # 启动步的列词会由第一次 new_column 覆写，无须给空游标保留查表行。
    hold = (*verdicts, *range(_STOP, stop + 1)) if with_hybrid_loop else (None, *verdicts, _STOP)
    hold_size = (5, 10) if with_hybrid_loop else (5, 8)
    return (
        _lookup('scan_next', next_steps, (10, 14), 1, 19, address),
        _lookup('new_column', ((s, 1) for s in starts), (5, 8), 23, 2, address),
        _lookup('hold_word', ((s, 1) for s in hold), hold_size, 13, 22, address),
        _lookup('capture_column', ((s, 1) for s in verdicts[::2]), (5, 6), 38, 26, address),
        _lookup('capture_half', ((verdicts[1], 1),), (5, 6), 53, 25, address),
    )
