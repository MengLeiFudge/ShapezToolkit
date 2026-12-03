"""在三层比较阵列中查找工道地址的后继。"""

from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_pin_catalog import _ROWS, _tile, _turn


_WIDTH = 9


def successor_records(start, end):
    """合法工道地址的后继表，供两种平台布局共用。"""
    return ((value, value + 1) for value in range(start, end))


def build_successor(max_stages):
    """逐板共享键与结果主干，最多每岛格布置 18 项。"""
    capacity = 3 * len(_ROWS)
    count = (max_stages + capacity - 1) // capacity
    parts, links = {}, []
    previous = None
    for i in range(count):
        row, col = divmod(i, _WIDTH)
        westward = row % 2
        if not col and i:
            side, x = ('W', _WIDTH) if westward else ('E', -1)
            for first in (True, False):
                turn = f'turn{row}-{first}'
                parts[turn] = (*_turn(side, first), (x, row - int(first)))
                links.extend((previous, name, turn, name) for name in ('word', 'page'))
                previous = turn
        name = f'values{i}'
        x = _WIDTH - 1 - col if westward else col
        start, end = i * max_stages // count, (i + 1) * max_stages // count
        tile = _tile(successor_records(start, end), first=not i, last=i + 1 == count)
        parts[name] = (*orient(tile, 2 * westward), (x, row))
        if previous is not None:
            links.extend((previous, port, name, port) for port in ('word', 'page'))
        previous = name
    blueprint, report = join_components(parts, links)
    report['inputs'] = {'count': report['inputs']['values0_word']}
    report['outputs'] = {'increment': report['outputs'][f'{previous}_page']}
    return blueprint, report
