"""叶端宏块的边缘端口分配与板内短距走线。"""

from copy import deepcopy

from ...mari.blueprint import Wiring
from ._snapshot_router import _join
from .ported_floor_overlay import _Floor, _site
from .ported_floor_wires import _shift


class LeafFloor(_Floor):
    def __init__(self, *args, faces=None, use_jumps=True, prefer_edge=True, route_budget=3000):
        super().__init__(*args)
        self.faces = faces
        self.face = None
        self.use_jumps = use_jumps
        self.prefer_edge = prefer_edge
        self.route_budget = route_budget

    def public(self, net, name, references, tree=None, *, goal=None):
        self.face = None if self.faces is None else self.faces.get(name)
        try:
            return super().public(net, name, references, tree, goal=goal)
        finally:
            self.face = None

    def edge_candidates(self, indices, references):
        candidates = super().edge_candidates(indices, references)
        if self.faces is None or (self.face is None and not self.prefer_edge):
            yield from candidates
            return
        left, top, right, bottom = self.bounds
        boundary = {(x, y) for x in range(left, right) for y in (top, bottom - 1)}
        boundary.update((x, y) for y in range(top, bottom) for x in (left, right - 1))
        accessible = boundary - self.board_at.keys()
        pending = list(sorted(accessible))
        while pending:
            tile = pending.pop()
            for direction in range(4):
                other = _shift(tile, direction)
                if self._within(other) and other not in self.board_at and other not in accessible:
                    accessible.add(other)
                    pending.append(other)
        for cost, index, tile, side, axis, level, adjacent in candidates:
            if adjacent not in accessible and self._within(adjacent):
                continue
            x, y = adjacent
            distances = right - 1 - x, bottom - 1 - y, x - left, y - top
            price = (4 * max(0, min(distances)) if self.face is None else
                     7 * max(0, distances[self.face]) + 24 * (side != self.face))
            yield cost + price, index, tile, side, axis, level, adjacent

    def local(self, net, pad, start, board):
        tree = (board.tracks(net) - board.pad_sites) | {start}
        board.route_budget = self.route_budget
        return _join(board, net, pad, tree, direct=True, flywire=self.use_jumps, protect_pads=True)

    def finish(self):
        if not self.use_jumps:
            return super().finish()
        merged = self.platforms.copy()
        jumps = {}
        for index, board in self.routers.items():
            entries = deepcopy(board).finish()['Entries'][0]['B']['Entries']
            platform = self.platforms[index]
            kept = [e for e in platform['B']['Entries'] if _site(e) not in self.removed[index]]
            merged[index] = dict(platform, B=dict(platform['B'], Entries=kept + entries))
            local = Wiring({'Entries': [dict(platform, B={'Entries': entries})]})
            for receiver, sender in local.short_ports.items():
                source = (index, *local.sites[sender][1:])
                target = (index, *local.sites[receiver][1:])
                jumps[target] = source
                self.pairs.append((source, target))
        wiring = Wiring({'Entries': merged})
        for sender, receiver in self.local_drivers:
            current, visited = sender, set()
            while current not in visited:
                visited.add(current)
                sources = wiring._direct_sources(wiring.lookup[current], 0)
                if len(sources) != 1 or sources[0][1] != 0:
                    raise ValueError(f'{sender} 的驱动不唯一')
                source = wiring.sites[sources[0][0]]
                if source == receiver:
                    break
                if source not in jumps:
                    raise ValueError(f'{sender} 未接至预期驱动 {receiver}')
                current = jumps[source]
            else:
                raise ValueError(f'{sender} 的走线成环')
        self.local_drivers.clear()
        return super().finish()
