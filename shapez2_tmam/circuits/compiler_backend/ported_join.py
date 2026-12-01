"""将已布线的有线组件按原生板缝对接。"""

from ...mari.blueprint import Wiring
from ..foundations import foundation_origin, foundation_tiles
from .ported_assembly import _index, require_public_access


def join_components(components, links, *, check_public=True):
    """组件为 (蓝图, 接口表, 岛格偏移)。连接为 (源组件, 输出, 目标组件, 输入)。"""
    if not components:
        raise ValueError('至少需要一个有线组件')
    boards, occupied, internal = [], set(), set()
    ports = {side: {} for side in ('inputs', 'outputs', 'observe')}
    for name, (blueprint, report, (dx, dy)) in components.items():
        base = len(boards)
        wiring = Wiring(blueprint['BP'])
        for source in blueprint['BP']['Entries']:
            x, y = source.get('X', 0) + dx, source.get('Y', 0) + dy
            kind, r = source['T'], source.get('R', 0)
            ox, oy = foundation_origin(kind, r)
            footprint = {(x + ox + a, y + oy + b) for a, b in foundation_tiles(kind, r)}
            if occupied & footprint or source.get('L', 0) or source.get('Z', 0):
                raise ValueError(f'{name} 的平台重叠或不在同一岛层')
            occupied.update(footprint)
            boards.append(dict(source, X=x, Y=y))
        for side, result in ports.items():
            result.update({(name, key): (base + index, port) for key, (index, port) in report.get(side, {}).items()})
        for dst, src in wiring.short_ports.items():
            if wiring.sites[dst][0] == wiring.sites[src][0]:
                continue
            receiver, sender = wiring.sites[dst], wiring.sites[src]
            internal.add(((base + receiver[0], *receiver[1:]), (base + sender[0], *sender[1:])))

    island = dict(next(iter(components.values()))[0]['BP'], Entries=boards)
    wiring = Wiring(island)
    expected = {(wiring.lookup[dst], wiring.lookup[src]) for dst, src in internal}
    for source, output, target, input_ in links:
        dst = ports['inputs'].pop((target, input_))
        src = ports['outputs'].pop((source, output))
        expected.add((_index(wiring, *dst), _index(wiring, *src)))
    actual = {(dst, src) for dst, src in wiring.short_ports.items() if wiring.sites[dst][0] != wiring.sites[src][0]}
    if actual != expected:
        raise ValueError(f'实体板缝失配，缺 {len(expected - actual)}，多 {len(actual - expected)}')
    report: dict = {side: {f'{module}_{port}': entry for (module, port), entry in values.items()}
              for side, values in ports.items()}
    if check_public:
        report['public_access'] = require_public_access(wiring)
    report.update(cross_flywires=len(actual), island_tiles=len(occupied), building_entries=len(wiring.entries))
    return {'V': 1137, 'BP': island}, report
