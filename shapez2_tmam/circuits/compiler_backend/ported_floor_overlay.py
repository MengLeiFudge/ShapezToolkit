"""优先借用已布平台的空格接线，必要时在外框内增补走廊。"""

from collections import defaultdict
from heapq import heappop, heappush
from itertools import count

from ...mari.blueprint import DIRECTIONS, Wiring, _kind, _rotate
from ...mari.ports import PORTS
from ..export_wiring_review import _building_cells
from ..foundations import TILE_SIZE, platform_ground, platform_interior
from ._snapshot_router import _join
from .ported_assembly import require_public_access
from .ported_floor_wires import _end, _notch, _shift, footprint
from .ported_layout import Notch, _RoutingBoard, _edge

_RX, _TX = 'WireTransmitterReceiver', 'WireTransmitterSender'


def _site(entry):
    return entry['X'], entry['Y'], entry.get('L', 0)


def _board(template):
    kind, rotation = template['T'], template.get('R', 0)
    board = _RoutingBoard(foundation=kind)
    board.ground = platform_interior(kind, rotation)
    board.origin_x = min(x for x, _ in board.ground)
    board.origin_y = min(y for _, y in board.ground)
    board.route_budget = 1500
    blocked = set()
    for entry in template['B']['Entries']:
        name = _kind(entry)
        body = _building_cells(entry, name)
        if body is None:
            raise ValueError(f'缺少建筑占地定义：{name}')
        board.occupied.update((x - board.origin_x, y - board.origin_y, z) for x, y, z in body)
        # 原器件的端口前留空，避免借道导线改变已布信号。
        turn = entry.get('R', 0)
        mirrored = entry['T'].endswith('Mirrored')
        a, b, c = _site(entry)
        if name in board.short_sites:
            board.short_sites[name].add((a - board.origin_x, b - board.origin_y, c, turn))
        for ports in PORTS[name]:
            for direction, x, y, z in ports:
                side = (turn + (-direction if mirrored else direction)) % 4
                x, y = _rotate(x, -y if mirrored else y, turn)
                dx, dy = DIRECTIONS[side]
                blocked.add((a + x + dx, b + y + dy, c + z))
    board.occupied.update((x - board.origin_x, y - board.origin_y, z)
                          for x, y, z in blocked if (x, y) in board.ground)
    return board


class _Floor:
    def __init__(self, components, bounds, blank_cost, existing_docks, route_attempts):
        self.components = components
        self.bounds = bounds
        self.blank_cost = blank_cost
        self.existing_docks = existing_docks
        self.route_attempts = route_attempts
        self.platforms, self.pairs, self.local_drivers = [], [], []
        self.groups, self.board_at, self.routers, self.roots = {}, {}, {}, {}
        self.inputs, self.outputs, self.observe = {}, {}, {}
        self.reserved = set()
        self.removed = defaultdict(set)
        self.moved = {}
        self.original_inputs = {}
        self.move_net = count(-1, -1)
        for name, (blueprint, report, (x, y)) in components.items():
            first = len(self.platforms)
            for platform in blueprint['BP']['Entries']:
                self.add(dict(platform, X=platform.get('X', 0) + x, Y=platform.get('Y', 0) + y))
            self.groups[name] = list(range(first, len(self.platforms)))
            for port, (index, pin) in report.get('observe', {}).items():
                self.observe[f'{name}_{port}'] = first + index, pin
            wiring = Wiring(blueprint['BP'])
            sites = [(first + board, *position) for board, *position in wiring.sites]
            self.pairs.extend((sites[sender], sites[receiver]) for receiver, sender in wiring.short_ports.items())
            for index, (_, inputs, _) in wiring.pins.items():
                for port in range(len(inputs)):
                    self.original_inputs[sites[index], port] = {
                        (sites[driver], output) for driver, output in wiring._direct_sources(index, port)
                    }
        self.original_count = len(self.platforms)
        wiring = Wiring({'Entries': self.platforms})
        self.seam_pairs = {(wiring.sites[s], wiring.sites[r]) for r, s in wiring.short_ports.items()} - set(self.pairs)

    def add(self, platform):
        if platform.get('Z', 0):
            raise ValueError('就地跨板布线要求组件在同一岛层 Z=0')
        index = len(self.platforms)
        for tile in footprint(platform):
            if tile in self.board_at:
                raise ValueError(f'平台重叠：{tile}')
            self.board_at[tile] = index
        self.platforms.append(platform)
        return index

    def known(self, endpoint, side):
        name, signal = endpoint
        index, pin = self.components[name][1][side][signal]
        return self.groups[name][index], pin

    def outside(self, endpoint, side):
        return _end(self.components[endpoint[0]], side, endpoint[1])

    def router(self, index, overlays):
        if index not in overlays:
            overlays[index] = (self.routers[index].fork() if index in self.routers else _board(self.platforms[index]))
        return overlays[index]

    def _within(self, tile):
        x, y = tile
        left, top, right, bottom = self.bounds
        return left <= x < right and top <= y < bottom

    def board(self, tile):
        if tile not in self.board_at:
            self.add({'T': 'Foundation_1x1', 'X': tile[0], 'Y': tile[1],
                      'B': {'$type': 'Building', 'BinaryVersion': 1137, 'Entries': []}})
        return self.board_at[tile]

    def edge(self, index, tile, side, axis, level, kind, net, overlays):
        board = self.router(index, overlays)
        notch = _notch(side, axis, level)
        platform = self.platforms[index]
        x = notch.x + TILE_SIZE * (tile[0] - platform.get('X', 0))
        y = notch.y + TILE_SIZE * (tile[1] - platform.get('Y', 0))
        notch = Notch(x, y, level, notch.side)
        dx, dy = DIRECTIONS[side]
        inner = x - dx - board.origin_x, y - dy - board.origin_y, level
        if inner in board.occupied or inner in board.traces:
            raise ValueError('凹口内侧已占用')
        ground = platform_ground(platform['T'], platform.get('R', 0))
        pad = _edge(board, kind, notch, net, ground)
        pin = dict(X=x, Y=y, L=level, R=notch.rotation(kind == _RX))
        return pad, (index, *_site(pin)), pin

    def local(self, net, pad, start, board):
        tree = (board.tracks(net) - board.pad_sites) | {start}
        return _join(board, net, pad, tree, direct=True, flywire=False, protect_pads=True)

    def move_dock(self, index, pin, tile, facing, kind, net):
        axis = (pin['Y'] if facing % 2 == 0 else pin['X']) % TILE_SIZE
        dx, dy = DIRECTIONS[facing]
        old = _site(pin)
        inner = old[0] - dx, old[1] - dy, old[2]
        entries = self.platforms[index]['B']['Entries']
        original = next((e for e in entries if _site(e) == inner), None)
        if original is None or _kind(original) not in ('WireForward', 'WireLeft', 'WireJunction', 'WireCross'):
            raise ValueError(f'原凹口内侧 {inner} 无可移接导线')
        turn = original.get('R', 0)
        directions = {(d + turn) % 4 for d, *_ in PORTS[_kind(original)][2]} - {facing}
        inner_net = next(self.move_net)
        other_kind = _TX if kind == _RX else _RX
        candidates = []
        for chunk in footprint(self.platforms[index]):
            for side in range(4):
                adjacent = _shift(chunk, side)
                mate = self.board_at.get(adjacent)
                if mate is None or mate == index or adjacent in self.reserved:
                    continue
                for a in range(8, 12):
                    for level in range(3):
                        if (chunk, side, a, level) != (tile, facing, axis, old[2]):
                            distance = abs(chunk[0] - tile[0]) + abs(chunk[1] - tile[1])
                            candidates.append((distance, side != facing, abs(level - old[2]), abs(a - axis),
                                               chunk, side, a, level, mate, adjacent))
        for _, _, _, _, chunk, side, a, level, mate, adjacent in sorted(candidates):
            trial = {}
            board = self.router(index, trial)
            board.short_sites[kind].discard((old[0] - board.origin_x, old[1] - board.origin_y, old[2], turn))
            seed = inner[0] - board.origin_x, inner[1] - board.origin_y, inner[2]
            board.occupied.discard(seed)
            for direction in sorted(directions):
                board.pad(seed, inner_net, direction, kind == _RX)
            try:
                tap, src, point = self.edge(index, chunk, side, a, level, kind, inner_net, trial)
                pad, dst, _ = self.edge(mate, adjacent, (side + 2) % 4, a, level, other_kind, net, trial)
            except ValueError:
                continue
            if not self.local(inner_net, tap, seed, board):
                continue
            self.routers.update(trial)
            self.removed[index].update((old, inner))
            self.moved[(index, *old)] = src
            for label, (i, previous) in self.observe.items():
                if i == index and _site(previous) == old:
                    self.observe[label] = index, point
            return mate, pad, adjacent, src, dst
        raise ValueError(f'P{index + 1} 的凹口 {pin} 无法移接相邻平台')

    def attach(self, endpoint, side, net):
        index, pin = self.known(endpoint, side)
        tile, facing, axis, level = self.outside(endpoint, side)
        adjacent = _shift(tile, facing)
        kind = _RX if side == 'outputs' else _TX
        key = (index, *_site(pin))
        trial = {}
        try:
            if adjacent not in self.board_at and (self.existing_docks or not self._within(adjacent)):
                raise ValueError('配对凹口没有可用的对面平台')
            mate = self.board(adjacent)
            pad, end, _ = self.edge(mate, adjacent, (facing + 2) % 4, axis, level, kind, net, trial)
        except ValueError:
            try:
                mate, pad, adjacent, key, end = self.move_dock(index, pin, tile, facing,
                                                               _TX if kind == _RX else _RX, net)
            except ValueError as error:
                raise ValueError(f'{endpoint} 无法接入板缝：{error}') from error
        else:
            self.routers.update(trial)
        self.pairs.append((key, end) if side == 'outputs' else (end, key))
        return mate, pad, adjacent

    def tile_at(self, index, pad):
        platform = self.platforms[index]
        board = self.routers[index]
        return (platform.get('X', 0) + (pad[0] + board.origin_x) // TILE_SIZE,
                platform.get('Y', 0) + (pad[1] + board.origin_y) // TILE_SIZE)

    def edge_candidates(self, indices, references):
        for index in indices:
            for tile in sorted(footprint(self.platforms[index])):
                cost = sum(abs(tile[0] - x) + abs(tile[1] - y) for x, y in references)
                for side in range(4):
                    adjacent = _shift(tile, side)
                    if adjacent in self.board_at:
                        continue
                    for level in range(3):
                        for axis in range(8, 12):
                            yield cost + 0.06 * level + 0.01 * abs(axis - 9), index, tile, side, axis, level, adjacent

    def public(self, net, name, references, tree=None, *, goal=None):
        # 输入沿外缘选凹口。输出先尝试从已有主干直接引出。
        receive = tree is None
        indices = range(len(self.platforms)) if receive else sorted(tree)
        for _, index, tile, side, axis, level, adjacent in sorted(self.edge_candidates(indices, references))[:450]:
            trial = {}
            try:
                pad, key, pin = self.edge(index, tile, side, axis, level, _RX if receive else _TX, net, trial)
            except ValueError:
                continue
            if not receive and not self.local(net, pad, tree[index], trial[index]):
                continue
            if receive and goal is not None:
                previous = self.routers.get(index)
                self.routers[index] = trial[index]
                self.roots[net, index] = key
                was_reserved = adjacent in self.reserved
                self.reserved.add(adjacent)
                try:
                    self.route(net, {index: pad}, goal)
                except ValueError:
                    if previous is None:
                        del self.routers[index]
                    else:
                        self.routers[index] = previous
                    del self.roots[net, index]
                    if not was_reserved:
                        self.reserved.remove(adjacent)
                    continue
                self.inputs[name] = index, pin
                return index, pad
            self.routers.update(trial)
            self.reserved.add(adjacent)
            if receive:
                self.inputs[name] = index, pin
                self.roots[net, index] = key
            else:
                self.outputs[name] = index, pin
                self.local_drivers.append((key, self.roots[net, index]))
            return index, pad
        if tree is not None:
            others = (index for index in range(len(self.platforms)) if index not in tree)
            for _, index, tile, side, axis, level, adjacent in sorted(self.edge_candidates(others, references))[:160]:
                trial = {}
                try:
                    pad, key, pin = self.edge(index, tile, side, axis, level, _TX, net, trial)
                except ValueError:
                    continue
                prior = self.routers.get(index)
                self.routers[index] = trial[index]
                was_reserved = adjacent in self.reserved
                self.reserved.add(adjacent)
                try:
                    self.route(net, tree, (index, pad, tile, key))
                except ValueError:
                    if prior is None:
                        del self.routers[index]
                    else:
                        self.routers[index] = prior
                    if not was_reserved:
                        self.reserved.remove(adjacent)
                    continue
                self.outputs[name] = index, pin
                return index, pad
        raise ValueError(f'公开信号 {name} 无可达凹口')

    def neighbors(self, index, forbidden):
        tiles = footprint(self.platforms[index]) if isinstance(index, int) else {index}
        for tile in sorted(tiles):
            for side in range(4):
                adjacent = _shift(tile, side)
                edge = tile, side, adjacent
                if adjacent in self.reserved or not self._within(adjacent) or edge in forbidden:
                    continue
                dest = self.board_at.get(adjacent, adjacent)
                if dest != index:
                    yield dest, edge

    def path(self, starts, end, forbidden):
        order = count()
        costs = dict.fromkeys(starts, 0.)
        heap = [(0., next(order), index) for index in sorted(starts)]
        parents = {}
        while heap:
            cost, _, index = heappop(heap)
            if cost != costs[index]:
                continue
            if index == end:
                break
            for other, edge in self.neighbors(index, forbidden):
                price = cost + 1 + (0.05 if isinstance(other, int) else self.blank_cost)
                if price < costs.get(other, float('inf')):
                    costs[other] = price
                    parents[other] = index, edge
                    heappush(heap, (price, next(order), other))
        else:
            raise ValueError('外框内没有可接通的路径')
        path = []
        while index not in starts:
            before, edge = parents[index]
            path.append((before, index, edge))
            index = before
        return index, path[::-1]

    def crossing(self, net, index, other, edge, start, goal, overlays, preferred_level=None):
        tile, side, adjacent = edge
        flip = (side + 2) % 4
        start_axis = (start[1] if side % 2 == 0 else start[0]) % TILE_SIZE

        def rank(slot):
            axis, level = slot
            penalty = 2 * abs(level - start[2]) + abs(axis - start_axis) / 4
            if preferred_level is not None:
                penalty += 3 * abs(level - preferred_level)
            return penalty + (abs(level - goal[2]) if goal is not None else 0), axis, level

        before, after = self.router(index, overlays), self.router(other, overlays)
        for axis, level in sorted(((a, z) for z in range(3) for a in range(8, 12)), key=rank):
            trial = {index: before.fork(), other: after.fork()}
            try:
                sender, src, _ = self.edge(index, tile, side, axis, level, _TX, net, trial)
                receiver, dst, _ = self.edge(other, adjacent, flip, axis, level, _RX, net, trial)
            except ValueError:
                continue
            if not self.local(net, sender, start, trial[index]):
                continue
            if goal is not None and not self.local(net, goal, receiver, trial[other]):
                continue
            overlays.update(trial)
            return src, dst, receiver
        raise ValueError(f'板缝无法接线：{edge}')

    def route(self, net, tree, end):
        index, pad, tile, key = end
        if index in tree:
            layout = self.router(index, {})
            if not self.local(net, pad, tree[index], layout):
                raise ValueError(f'岛格 {tile} 的板内走线不通')
            self.routers[index] = layout
            self.local_drivers.append((key, self.roots[net, index]))
            return
        forbidden = set()
        for _ in range(self.route_attempts):
            head, path = self.path(tree, index, forbidden)
            start = tree[head]
            start_key = self.roots[net, head]
            overlays, updates, roots = {}, {}, {}
            pairs, checks = [], []
            snapshot = len(self.platforms)
            for old, new, edge in path:
                if not isinstance(old, int):
                    old = self.board_at[old]
                if not isinstance(new, int):
                    new = self.board(new)
                try:
                    src, dst, start = self.crossing(net, old, new, edge, start, pad if new == index else None, overlays,
                                                    pad[2] if self.existing_docks else None)
                except ValueError:
                    forbidden.add(edge)
                    for platform in self.platforms[snapshot:]:
                        for point in footprint(platform):
                            del self.board_at[point]
                    del self.platforms[snapshot:]
                    break
                pairs.append((src, dst))
                checks.append((src, start_key))
                start_key = dst
                roots[net, new] = dst
                updates[new] = start
            else:
                self.routers.update(overlays)
                self.pairs.extend(pairs)
                self.local_drivers.extend(checks + [(key, start_key)])
                self.roots.update(roots)
                tree.update(updates)
                return
        raise ValueError(f'岛格 {tile} 的板缝走线不通')

    def finish(self):
        for index, board in self.routers.items():
            native = board.finish()['Entries'][0]['B']['Entries']
            platform = self.platforms[index]
            retained = [e for e in platform['B']['Entries'] if _site(e) not in self.removed[index]]
            self.platforms[index] = dict(platform, B=dict(platform['B'], Entries=retained + native))
        island = {'$type': 'Island', 'BinaryVersion': 1137, 'Entries': self.platforms}
        wiring = Wiring(island)
        pairs = {(wiring.sites[s], wiring.sites[r]) for r, s in wiring.short_ports.items()}
        if pairs != set(self.pairs):
            raise ValueError('解码短距端口配对与连接图不一致')
        for (pin, port), wanted in self.original_inputs.items():
            index = wiring.lookup[self.moved.get(pin, pin)]
            actual = {(wiring.sites[driver], output) for driver, output in wiring._direct_sources(index, port)}
            if actual != {(self.moved.get(driver, driver), output) for driver, output in wanted}:
                raise ValueError(f'重布改变原有输入的驱动：{pin} 端口 {port}')
        for sender, receiver in self.local_drivers:
            if wiring._direct_sources(wiring.lookup[sender], 0) != [(wiring.lookup[receiver], 0)]:
                raise ValueError(f'板内转接端口 {sender} 未由 {receiver} 独立驱动')
        passages = list(range(self.original_count, len(self.platforms)))
        corridor_boards = [self.groups[name][i] for name, (_, report, _) in self.components.items()
                           for i in report.get('corridor_boards', ())]
        report: dict = dict(inputs=self.inputs, outputs=self.outputs, observe=self.observe, components=self.groups,
                            corridor_tiles=len(passages), corridor_boards=corridor_boards + passages)
        _measure(wiring, report)
        return {'V': 1137, 'BP': island}, report


def _measure(wiring, report):
    report.update(building_entries=len(wiring.entries), island_tiles=sum(len(footprint(p)) for p in wiring.platforms),
                  cross_flywires=sum(wiring.sites[s][0] != wiring.sites[r][0] for r, s in wiring.short_ports.items()),
                  public_access=require_public_access(wiring))
    if len(report['public_access']) != len(report['inputs']) + len(report['outputs']):
        raise ValueError('解码未配对的凹口数与公开端口表不符')


def wire_in_place(components, nets, published, bounds, *, blank_cost, existing_docks=False, route_attempts=21,
                  route_first=(), check_single_input=False, floor_factory=None):
    """接通组件端口。以 ``(None, name)`` 作源的网从外框取公开输入。"""
    floor = (floor_factory or _Floor)(components, bounds, blank_cost, existing_docks, route_attempts)
    nets, published = nets.copy(), published.copy()
    ends = [port for sinks in nets.values() for port in sinks]
    targets = set(ends)
    if len(targets) != len(ends):
        raise ValueError('一个组件输入不能接多个来源')
    starts = {port for port in nets if port[0] is not None}
    docks = set()
    for ports, side in ((starts, 'outputs'), (targets, 'inputs')):
        for port in ports:
            tile, facing, _, _ = floor.outside(port, side)
            docks.add(_shift(tile, facing))
    for name, (_, report, _) in components.items():
        for side, active in (('inputs', targets), ('outputs', starts)):
            for signal in report[side]:
                port = name, signal
                if port in active:
                    continue
                tile, facing, _, _ = floor.outside(port, side)
                adjacent = _shift(tile, facing)
                if adjacent not in floor.board_at and adjacent not in docks:
                    floor.reserved.add(adjacent)
                    (floor.inputs if side == 'inputs' else floor.outputs)[signal] = floor.known(port, side)
                elif side == 'inputs':
                    nets[None, signal] = [port]
                else:
                    nets[port] = []
                    published[port] = signal
    direct = set()
    if floor.seam_pairs:
        out = {(index, *_site(pin)): src for src in nets if src[0] is not None
               for index, pin in (floor.known(src, 'outputs'),)}
        incoming = {(index, *_site(pin)): src for src, sinks in nets.items() for dst in sinks
                    for index, pin in (floor.known(dst, 'inputs'),)}
        for sender, receiver in sorted(floor.seam_pairs):
            source = out.get(sender)
            if source is None or incoming.get(receiver) != source or len(nets[source]) != 1 or source in published:
                raise ValueError(f'相邻组件原有凹口意外配对：{sender} → {receiver}')
            direct.add(source)
            floor.pairs.append((sender, receiver))
    roots, branches = {}, {}
    for net, (source, targets) in enumerate(nets.items()):
        if source in direct:
            continue
        if source[0] is not None:
            index, pad, _ = floor.attach(source, 'outputs', net)
            roots[net] = index, pad
            floor.roots[net, index] = floor.pairs[-1][1]
        doors = []
        for target in targets:
            index, pad, tile = floor.attach(target, 'inputs', net)
            doors.append((index, pad, tile, floor.pairs[-1][0]))
        branches[net] = doors
    sources = list(nets)
    first = {port: rank for rank, port in enumerate(route_first)}
    for net in sorted(branches, key=lambda n: (first.get(sources[n], len(first)), -len(branches[n]))):
        source, doors = sources[net], branches[net]
        if net in roots:
            index, pad = roots[net]
        else:
            goal = doors[0] if check_single_input and len(doors) == 1 else None
            index, pad = floor.public(net, source[1], [door[2] for door in doors], goal=goal)
            if goal is not None:
                doors.clear()
        tree = {index: pad}
        while doors:
            def distance(door):
                x, y = door[2]
                return min(abs(x - a) + abs(y - b) for a, b in (floor.tile_at(i, p) for i, p in tree.items()))

            door = min(doors, key=distance)
            try:
                floor.route(net, tree, door)
            except ValueError as error:
                raise ValueError(f'{source} 至 {door[2]} 接线失败：{error}') from error
            doors.remove(door)
        if source in published:
            floor.public(net, published[source], [floor.tile_at(index, pad)], tree)
    return floor.finish()


def trim_unused_wires(blueprint, report):
    """保留所有计算器件、接口、观察口及其全部上游导线。"""
    wiring = Wiring(blueprint['BP'])
    interfaces = ('inputs', 'outputs', 'observe')
    active = {wiring.lookup[(i, *_site(pin))] for side in interfaces for i, pin in report[side].values()}
    active.update(i for i, (_, entry) in enumerate(wiring.entries) if not _kind(entry).startswith('Wire'))
    pending, nets = sorted(active), set()
    while pending:
        index = pending.pop()
        for pin in wiring.pins[index][1]:
            root = wiring._find(pin)
            if root in nets:
                continue
            nets.add(root)
            for source, _ in wiring.drivers[root]:
                active.add(source)
                if source in wiring.short_ports:
                    sender = wiring.short_ports[source]
                    active.add(sender)
                    pending.append(sender)
    active.update(i for i, (_, _, wires) in wiring.pins.items() if any(wiring._find(pin) in nets for pin in wires))
    content = defaultdict(list)
    for i, (board, entry) in enumerate(wiring.entries):
        if i in active:
            content[board].append(entry)
    order = sorted(content)
    remap = {old: new for new, old in enumerate(order)}
    entries = [dict(wiring.platforms[i], B=dict(wiring.platforms[i]['B'], Entries=content[i])) for i in order]
    component_boards = {i for ids in report['components'].values() for i in ids}
    report['corridor_tiles'] = sum(len(footprint(wiring.platforms[i])) for i in order if i not in component_boards)
    for side in interfaces:
        report[side] = {name: (remap[i], pin) for name, (i, pin) in report[side].items()}
    report['components'] = {name: [remap[i] for i in ids if i in remap] for name, ids in report['components'].items()}
    report['corridor_boards'] = [remap[i] for i in report['corridor_boards'] if i in remap]
    blueprint['BP']['Entries'] = entries
    _measure(Wiring(blueprint['BP']), report)
    return blueprint, report
