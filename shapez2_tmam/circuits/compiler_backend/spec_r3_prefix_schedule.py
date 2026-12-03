"""单通道共享前缀的访问顺序。"""

from dataclasses import dataclass

from .stream_bus_register import snapshot_register_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance


@dataclass(frozen=True)
class Visit:
    address: int
    level: int | None
    quadrant: int | None
    mate: int | None
    prepare: bool
    commit: bool
    next_address: int


def schedule_rows(*, cut=0):
    """每层先冻结四个准备标签，再从旧高度和冻结标签逐列写回。

    第四次写回后环首返回原列，才能发布全组高度或推进到下一层。
    0 由启动握手离开，41 持续保持结果。
    """
    if cut not in (0, 1):
        raise ValueError('切向须为 0 或 1')
    rows = [Visit(0, None, None, None, False, False, 0)]
    partner_mask = 1 if cut == 0 else 3
    for level in range(5, 0, -1):
        for offset in range(8):
            address = len(rows)
            q = offset % 4
            rows.append(Visit(address, level, q, q ^ partner_mask, offset < 4, offset == 7, address + 1))
    done = len(rows)
    rows.append(Visit(done, None, None, None, False, False, done))
    return tuple(rows)


CURSOR_OUTPUTS = {
    'address': 'prefix_cursor.out_f0',
    **{name: f'cursor_{name}.value' for name in ('level', 'quadrant', 'prepare', 'apply', 'commit', 'done')},
}


def cursor_tiles(controls, *, page, x, y, with_commit=True):
    """用相同 A/B 控制推进 40 个访问拍。B 组清空后地址为空。"""
    address = CURSOR_OUTPUTS['address']
    rows = schedule_rows()
    cursor = Instance('prefix_cursor', snapshot_register_cell(1), controls | {'f0': 'cursor_next.value'})
    live = rows[1:-1]
    tile_data = (
        ('next', ((None, 1), *((row.address, row.next_address) for row in rows[1:])), (5, 32)),
        ('level', tuple((row.address, row.level) for row in live), (5, 32)),
        ('quadrant', tuple((row.address, row.quadrant) for row in live), (5, 32)),
        ('prepare', tuple((row.address, 1) for row in live if row.prepare), (5, 18)),
        ('apply', tuple((row.address, 1) for row in live if not row.prepare), (5, 18)),
        ('commit', tuple((row.address, 1) for row in live if row.commit), (5, 8)),
        ('done', ((rows[-1].address, 1),), (5, 6)),
    )
    tiles = [(cursor, page, x + 50, y + 8)]
    for i, (name, records, size) in enumerate(tile_data):
        if name == 'commit' and not with_commit:
            continue
        cell = lookup_cell(records, size=size, key_pad=(2, 0), result_pad=(2, 0))
        tiles.append((Instance(f'cursor_{name}', cell, {'key': address}), page, x + 7 * i, y))
    return tuple(tiles)
