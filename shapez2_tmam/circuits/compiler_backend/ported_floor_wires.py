"""在已布组件之间分配同岛层的走廊和凹口。"""

from collections import defaultdict
from copy import deepcopy
from heapq import heappop, heappush

from ...mari.blueprint import DIRECTIONS
from ..foundations import TILE_SIZE, foundation_origin, foundation_tiles, rotate_cell
from .ported_assembly import _wire_corridor
from .ported_join import join_components
from .ported_layout import Notch

_SIDES = 'ESWN'
_FOUNDATION = 'Foundation_1x1'


def orient(component, rotation=0):
    """旋转整件，并让左上岛格成为放置原点。"""
    source, report = component
    entries = []
    report = deepcopy(report)

    def turn(item):
        x, y = rotate_cell(item['X'], item['Y'], rotation)
        return dict(item, X=x, Y=y, R=(item.get('R', 0) + rotation) % 4)

    # 同构模板可能共用 B。每个实例从原始坐标独立旋转。
    for platform in source['BP']['Entries']:
        x, y = platform.get('X', 0), platform.get('Y', 0)
        x, y = ((x, y), (-y, x), (-x, -y), (y, -x))[rotation]
        payload = platform['B']
        entries.append(dict(platform, X=x, Y=y, R=(platform.get('R', 0) + rotation) % 4,
                            B=dict(payload, Entries=[turn(item) for item in payload['Entries']])))
    for side in ('inputs', 'outputs', 'observe'):
        if side in report:
            report[side] = {name: (board, turn(item)) for name, (board, item) in report[side].items()}
    footprints = [footprint(platform) for platform in entries]
    x0 = min(x for shape in footprints for x, _ in shape)
    y0 = min(y for shape in footprints for _, y in shape)
    for platform in entries:
        platform['X'] -= x0
        platform['Y'] -= y0
    return dict(source, BP=dict(source['BP'], Entries=entries)), report


def footprint(platform, offset=(0, 0)):
    kind, rotation = platform['T'], platform.get('R', 0)
    ox, oy = foundation_origin(kind, rotation)
    x, y = offset[0] + platform.get('X', 0) + ox, offset[1] + platform.get('Y', 0) + oy
    return {(x + dx, y + dy) for dx, dy in foundation_tiles(kind, rotation)}


def _shift(tile, facing):
    dx, dy = DIRECTIONS[facing]
    return tile[0] + dx, tile[1] + dy


def _end(component, side, name):
    blueprint, report, offset = component
    board, point = report[side][name]
    platform = blueprint['BP']['Entries'][board]
    x = platform.get('X', 0) + offset[0] + point['X'] // TILE_SIZE
    y = platform.get('Y', 0) + offset[1] + point['Y'] // TILE_SIZE
    facing = (point['R'] + 2 * (side == 'inputs')) % 4
    along_edge = point['Y'] if facing % 2 == 0 else point['X']
    return (x, y), facing, along_edge % TILE_SIZE, point['L']


def _notch(facing, axis, layer):
    x, y = ((17, axis), (axis, 17), (2, axis), (axis, 2))[facing]
    return Notch(x, y, layer, _SIDES[facing])


def _path(tree, goal, allowed, loads, seams, occupied, weight, capacity):
    if goal in tree:
        return []
    heap = [(0, point) for point in sorted(tree)]
    distance = dict.fromkeys(tree, 0)
    previous = {}
    while heap:
        price, point = heappop(heap)
        if price != distance[point]:
            continue
        if point == goal:
            result = []
            while point not in tree:
                parent, facing = previous[point]
                result.append((parent, facing, point))
                point = parent
            return result[::-1]
        for facing in range(4):
            other = _shift(point, facing)
            reverse = (facing + 2) % 4
            if (other not in allowed or len(loads[other]) >= capacity or len(seams[point, facing]) >= 12
                    or len(seams[other, reverse]) >= 12):
                continue
            charge = price + 1 + 3 * len(loads[other]) + (0 if other in occupied else weight)
            if charge < distance.get(other, float('inf')):
                distance[other] = charge
                previous[other] = point, facing
                heappush(heap, (charge, other))
    raise ValueError(f'找不到通往 {goal} 的走廊')


def _floor_routes(components, nets, bounds, reuse_weight, capacity):
    """按信号树布线；一个来源的多消费者从同一条走廊主干取值。"""
    taken = {tile for blueprint, _, offset in components.values()
             for p in blueprint['BP']['Entries'] for tile in footprint(p, offset)}
    starts = set(nets)
    targets = [target for branch in nets.values() for target in branch]
    ends = set(targets)
    if len(ends) != len(targets):
        raise ValueError('走廊输入口有多个来源')
    fixed, public = [], set()
    links = []
    for module, component in components.items():
        for side, used in (('inputs', ends), ('outputs', starts)):
            for name in component[1][side]:
                endpoint = (module, name)
                tile, facing, axis, layer = _end(component, side, name)
                outside = _shift(tile, facing)
                if endpoint not in used:
                    if outside in taken:
                        raise ValueError(f'{endpoint} 的公开口朝向平台 {outside}')
                    public.add(outside)
                else:
                    fixed.append((endpoint, side, outside, (facing+2) % 4, axis, layer))
    x0, y0, x1, y1 = bounds
    allowed = {(x, y) for x in range(x0, x1) for y in range(y0, y1)} - taken - public
    inputs, outputs, loads, seams = (defaultdict(dict) for _ in range(4))
    homes = {}

    def name(point):
        return f'bus{point[0]}:{point[1]}'

    for port, side, point, facing, axis, layer in fixed:
        if point not in allowed:
            raise ValueError(f'{port} 的接线格 {point} 被占用或超出外框')
        homes[side, port] = point
        seams[point, facing][axis, layer] = True
        pad = _notch(facing, axis, layer)
        if side == 'outputs':
            inputs[point][port] = pad
            loads[point][port] = True
            links.append((*port, name(point), str(port)))
        else:
            outputs[point][port] = pad
            links.append((name(point), str(port), *port))

    branches = {target: source for source, targets in nets.items() for target in targets}
    occupied = set(homes.values())
    for lane, (signal, targets) in enumerate(nets.items()):
        tree = {homes['outputs', signal]}
        offset = 8 + lane // 3 % 4
        preferred_layer = lane % 3
        left = set(targets)
        while left:
            def distance(end):
                a, b = homes['inputs', end]
                return min(abs(a - x) + abs(b - y) for x, y in tree), end
            target = min(left, key=distance)
            left.remove(target)
            goal = homes['inputs', target]
            for point, facing, other in _path(tree, goal, allowed, loads, seams, occupied, reuse_weight, capacity):
                reverse = (facing + 2) % 4
                incoming = inputs[point][signal]
                straight = incoming.side == _SIDES[reverse]
                slots = ((a, z) for z in range(3) for a in range(8, 12)
                         if (a, z) not in seams[point, facing] and (a, z) not in seams[other, reverse])
                def rank(pair):
                    axis, layer = pair
                    if straight:
                        source_axis = incoming.x if facing % 2 else incoming.y
                        return layer != incoming.level, abs(axis - source_axis), pair
                    return layer != preferred_layer, abs(axis - offset), pair
                axis, layer = min(slots, key=rank)
                seams[point, facing][axis, layer] = seams[other, reverse][axis, layer] = True
                tap = (signal, other)
                outputs[point][tap] = _notch(facing, axis, layer)
                branches[tap] = signal
                inputs[other][signal] = _notch(reverse, axis, layer)
                loads[other][signal] = True
                tree.add(other)
                occupied.add(other)
                links.append((name(point), str(tap), name(other), str(signal)))
    return inputs, outputs, occupied, branches, links


def wire_floor(components, nets, bounds, *, reuse_weight=5, capacity=9):
    """按信号树生成走廊，每一条原生板缝与连接图核对。"""
    inputs, outputs, occupied, branches, links = _floor_routes(components, nets, bounds, reuse_weight, capacity)
    components = components.copy()
    for point in sorted(occupied):
        try:
            bp, r = _wire_corridor(_FOUNDATION, {str(port): str(branches[port]) for port in outputs[point]},
                                   {str(net): pad for net, pad in inputs[point].items()},
                                   {str(port): pad for port, pad in outputs[point].items()})
        except ValueError as error:
            raise ValueError(f'{point} 的走廊线束无法布通：{error}') from error
        ports = {side: {n: (0, pad) for n, pad in r[side].items()} for side in ('inputs', 'outputs')}
        components[f'bus{point[0]}:{point[1]}'] = bp, ports, point
    blueprint, report = join_components(components, links)
    report['corridor_tiles'] = len(occupied)
    report['corridor_boards'] = list(range(len(blueprint['BP']['Entries']) - len(occupied), len(blueprint['BP']['Entries'])))
    return blueprint, report
