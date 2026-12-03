"""R3 四列原层采样的稠密调度表。"""

from .stream_dense_cells import lookup_cell
from .stream_pack import Instance


_SCAN_ROWS = 5
_COLUMN_STEPS = _SCAN_ROWS + 1
_STOP = 4 * _COLUMN_STEPS + 1


def _lookup(name, records, size, x, y, address):
    cell = lookup_cell(records, size=size, key_pad=(2, 0), result_pad=(2, 0))
    return Instance(name, cell, {'key': address}), 0, x, y


def schedule_tiles(address):
    """每列五次追加再采样判定，最后停在第 25 步供调用方读取。"""
    starts = tuple(range(1, _STOP, _COLUMN_STEPS))
    verdicts = tuple(range(_COLUMN_STEPS, _STOP, _COLUMN_STEPS))
    next_steps = ((None, 1), *((s, min(s + 1, _STOP)) for s in range(1, _STOP + 1)))
    return (
        _lookup('scan_next', next_steps, (10, 14), 1, 19, address),
        _lookup('new_column', ((s, 1) for s in starts), (5, 8), 23, 2, address),
        _lookup('hold_word', ((s, 1) for s in (None, *verdicts, _STOP)), (5, 8), 13, 22, address),
        _lookup('capture_column', ((s, 1) for s in verdicts[::2]), (5, 6), 38, 26, address),
        _lookup('capture_half', ((verdicts[1], 1),), (5, 6), 53, 25, address),
    )
