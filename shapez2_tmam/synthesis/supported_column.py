"""四象限任意高度的带普通柱列构造，见参考卷 02-11。"""

from dataclasses import dataclass

from .physics import EMPTY, PIN, Shape
from .recipe import Builder, Recipe


def gaps(column: tuple[str, ...] | list[str]) -> list[tuple[int, int]]:
    """返回晶体下洞及最近下方材料的层号。"""
    result = []
    below = -1
    for z, cell in enumerate(column):
        if z and cell[0] == "c" and column[z - 1] == EMPTY:
            result.append((z, below))
        if cell != EMPTY:
            below = z
    return result


def supported_column(column: tuple[str, ...]) -> bool:
    """在列 A 已通过的前提下检查底部资源 D 或区间终点 E。"""
    bottom = next((z for z, cell in enumerate(column) if cell[0] == "c"), None)
    if bottom is None or column[0] == PIN or column[:bottom].count(EMPTY) >= 2:
        return True
    for z, lower in gaps(column):
        if z + 3 <= len(column) and all(cell[0] == "c" for cell in column[z:z + 3]):
            continue
        previous = next((r for r in range(lower, -1, -1) if column[r][0] == "c"), -1)
        if previous < 0 and column[0] != EMPTY:
            continue
        if not any(column[r] != EMPTY and column[r + 1] != EMPTY for r in range(previous + 1, lower)):
            return False
    return True


@dataclass(frozen=True)
class Drop:
    source: int
    destination: int
    crystal_base: int | None = None


class SupportedColumnBuilder:
    """主列固定在 q0。必要时交接支柱，按记录恢复悬空普通格。"""

    def __init__(self, builder: Builder, near: int):
        self.builder = builder
        self.rules = builder.rules
        self.near = near
        self.far = 4 - near
        self.start = 0 if near == 1 else 3
        self.other_start = 3 if near == 1 else 0
        self.plain: tuple[str, ...] = ("Cu",) * self.rules.height

    def build(self, column: tuple[str, ...]) -> Recipe:
        """调用方已检查列条件；保留指定材料和完整普通柱。"""
        top = max((z for z, cell in enumerate(column) if cell[0] == "c"), default=-1)
        if top < 0:
            shape = self._shape(column)
            result = self.builder.noncrystal(shape)
        else:
            core = column[:top + 1]
            if not gaps(core):
                result = self._regular(core)
            elif core[0] == PIN:
                raised, drops = self._normalize(core)
                padded = tuple(cell if cell != EMPTY else "cr" for cell in raised)
                deleted = {z for z, cell in enumerate(raised) if cell == EMPTY and raised[z + 1] != EMPTY}
                result = self._batch(self._prepare(padded[1:]), drops, deleted)
            elif core[:next(z for z, cell in enumerate(core) if cell[0] == "c")].count(EMPTY) >= 2:
                result = self._clear_bottom(core)
            else:
                result = self._restore_intervals(core)
            if top + 1 < len(column):
                result = self._replace_helper(result, self._pillar(self.plain[:top + 1], self.far), self.start)
                result = self._replace_helper(result, self._pillar(self.plain[:top + 1], self.near), self.other_start)
                result = self.builder.append_noncrystal(result, self._shape(column))
        if result is None or result.result != self._shape(column):
            raise RuntimeError("通用带柱列构造未复原目标格位")
        return result

    def _shape(self, column: tuple[str, ...]) -> Shape:
        cells = {(z, 0): cell for z, cell in enumerate(column) if cell != EMPTY}
        cells.update({(z, self.near): cell for z, cell in enumerate(self.plain)})
        shape = self.rules.fold(cells)
        assert shape is not None
        return shape

    def _pillar(self, column: tuple[str, ...], q: int) -> Recipe:
        result = self.builder.column(column, q)
        assert result is not None
        return result

    def _prepare(self, main: tuple[str, ...]) -> Recipe:
        pillar = self._pillar(main, 0)
        return self.builder.join(pillar, self._pillar(self.plain, self.near), self.other_start)

    def _replace_helper(self, source: Recipe, helper: Recipe, start: int) -> Recipe:
        """先接另一侧支柱，从交叉切向保留主列与新柱。"""
        joined = self.builder.join(source, helper, start)
        return self.builder.window(joined, (3 - start) % 4)

    def _regular(self, main: tuple[str, ...]) -> Recipe:
        deleted = {z for z, cell in enumerate(main) if cell == EMPTY}
        source = self._prepare(tuple("cr" if z in deleted else cell for z, cell in enumerate(main)))
        if deleted:
            trigger = tuple("cr" if z in deleted else cell for z, cell in enumerate(self.plain))
            source = self.builder.join(source, self._pillar(trigger, self.far), self.start)
            source = self.builder.window(source, self.start)
        return source

    def _weak_drop(self, source: Recipe, level: int) -> Recipe:
        support = (*self.plain[:level], PIN, *self.plain[level + 1:])
        adjusted = self._replace_helper(source, self._pillar(support, self.far), self.start)
        return self._replace_helper(adjusted, self._pillar(self.plain, self.near), self.other_start)

    def _ring_drop(self, source: Recipe, drop: Drop, crystal: int) -> Recipe:
        for level in range(drop.source, drop.destination, -1):
            support = list(self.plain)
            support[level - 1] = "cr"
            support[crystal + 1] = PIN
            adjusted = self._replace_helper(source, self._pillar(tuple(support), self.far), self.start)
            trigger = (*self.plain[:level - 1], "cr", *self.plain[level:])
            adjusted = self.builder.join(adjusted, self._pillar(trigger, 2), self.other_start)
            adjusted = self.builder.window(adjusted, self.other_start)
            source = self._replace_helper(adjusted, self._pillar(self.plain, self.near), self.other_start)
        return source

    @staticmethod
    def _normalize(core: tuple[str, ...] | list[str]) -> tuple[list[str], list[Drop]]:
        raised = list(core)
        drops = []
        for z, lower in gaps(core):
            raised[z - 1], raised[lower] = raised[lower], EMPTY
            drops.append(Drop(z - 1, lower))
        return raised, drops

    def _restore_intervals(self, core: tuple[str, ...]) -> Recipe:
        raised = list(core)
        drops = []
        for z, lower in gaps(core):
            if z + 3 <= len(core) and all(cell[0] == "c" for cell in core[z:z + 3]):
                raised[z - 1], raised[lower] = raised[lower], EMPTY
                drops.append(Drop(z - 1, lower, z))
                continue
            level = z - 1
            while True:
                raised[level], raised[lower] = raised[lower], EMPTY
                drops.append(Drop(level, lower))
                if lower == 0 or raised[lower - 1] != EMPTY:
                    break
                level = lower - 1
                lower = next(r for r in range(level - 1, -1, -1) if raised[r] != EMPTY)
        result = self._regular(tuple(raised))
        for drop in sorted(drops, key=lambda move: move.source, reverse=True):
            if drop.crystal_base is None:
                result = self._weak_drop(result, drop.source)
            else:
                result = self._ring_drop(result, drop, drop.crystal_base)
        return result

    def _batch(self, source: Recipe, drops: list[Drop], deleted: set[int]) -> Recipe:
        removed = deleted.union(*(range(drop.destination, drop.source) for drop in drops))
        levels = {drop.source for drop in drops}
        # 掩码记录抬升后的格位，辅助柱要低一层准备。
        bridge = tuple("cr" if z + 1 in removed else cell for z, cell in enumerate(self.plain))
        slots = tuple(PIN if z + 1 in levels else cell for z, cell in enumerate(self.plain))
        source = self._replace_helper(source, self._pillar(self.plain, self.far), self.start)
        source = self._replace_helper(source, self._pillar(bridge, self.near), self.other_start)
        support = self.builder.join(self._pillar(slots, self.far),
                                    self._pillar(("cr",) * self.rules.height, 2), self.other_start)
        combined = self.builder.join(source, support, self.start)
        cut = self.builder.window(self.builder.apply("pin", combined), self.other_start)
        return self._replace_helper(cut, self._pillar(self.plain, self.near), self.other_start)

    def _clear_bottom(self, core: tuple[str, ...]) -> Recipe:
        packed = list(core)
        moves = []
        while any(cell != EMPTY for cell in packed[:2]):
            first = next(z for z, cell in enumerate(packed) if cell != EMPTY)
            gap = next(z for z in range(first, len(packed)) if packed[z] == EMPTY)
            upper = next(z for z in range(gap + 1, len(packed)) if packed[z] != EMPTY)
            length = gap - first
            raised = upper - length
            materials = packed[first:gap]
            packed[first:upper] = [EMPTY] * (raised - first) + materials
            moves.append((first, raised, length))
        raised, drops = self._normalize(packed)
        source = self._regular(tuple(raised[1:]))
        if moves and moves[-1][0] == 1:
            _, level, _ = moves[-1]
            early = next((drop for drop in drops if drop.destination == level + 1), None)
            if early is not None:
                source = self._weak_drop(source, early.source - 1)
                drops.remove(early)
            drops.append(Drop(level, 1))
        source = self._batch(source, drops, set())
        for first, raised_start, length in reversed(moves):
            for index in range(int(first == 1), length):
                source = self._weak_drop(source, raised_start + index)
        return source
