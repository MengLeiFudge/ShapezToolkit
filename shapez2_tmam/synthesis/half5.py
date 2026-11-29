"""六象限五层双向剥离失败半形的局部构造，见参考卷 03-14。"""

from collections.abc import Callable, Iterator
from functools import cache
from itertools import product

from .corners import CornerBuilder
from .physics import EMPTY, PIN, Position, Shape
from .recipe import Builder, Recipe

_MATERIALS = (EMPTY, "Cu", PIN, "cr")


def _kind(cell: str) -> str:
    if cell[0] == "c":
        return "cr"
    return cell if cell in (EMPTY, PIN) else "Cu"


def _needs_neighbor(column: tuple[str, ...]) -> Iterator[tuple[int, ...]]:
    z = 1
    while z < len(column):
        if column[z - 1] != EMPTY or column[z] in (EMPTY, PIN):
            z += 1
            continue
        start = z
        z += 1
        if column[start][0] == "c":
            while z < len(column) and column[z][0] == "c":
                z += 1
        yield tuple(range(start, z))


def _holds(neighbor: tuple[str, ...], groups: tuple[tuple[int, ...], ...]) -> bool:
    return all(any(neighbor[z] not in (EMPTY, PIN) for z in group) for group in groups)


@cache
def _admissible_columns() -> tuple[tuple[str, ...], ...]:
    return tuple(column for column in product(_MATERIALS, repeat=5) if CornerBuilder.admissible(column))


@cache
def _cut_columns(target: tuple[str, ...], forbidden: int) -> tuple[tuple[str, ...], ...]:
    """按保留晶体及保序的 N/P 来源生成单列，记录可牺牲晶体。"""
    retained = [z for z, cell in enumerate(target) if cell == "cr"]
    ordinary = [(z, cell) for z, cell in enumerate(target) if cell not in (EMPTY, "cr")]
    sources = []
    for column in _admissible_columns():
        if any(column[z] != "cr" for z in retained):
            continue
        if any(cell == "cr" and forbidden & (1 << z) for z, cell in enumerate(column)):
            continue
        old = [(z, cell) for z, cell in enumerate(column) if cell not in (EMPTY, "cr")]
        if len(old) != len(ordinary):
            continue
        if all(mat == expected and z >= floor and not any(floor <= r <= z for r in retained)
               for (z, mat), (floor, expected) in zip(old, ordinary)):
            sources.append(column)
    return tuple(sources)


class FiveLayerHalf:
    """只在三列半形通过必要条件但不能剥离时寻找局部制造证书。"""

    def __init__(self, builder: Builder, paired_halves: Callable[[Shape, int], Recipe | None]):
        self.builder = builder
        self.rules = builder.rules
        self.corners = CornerBuilder(builder)
        self.paired_halves = paired_halves

    def build(self, target: Shape) -> Recipe | None:
        columns = self._columns(target)
        cells = self.rules.cells(target)
        if (not all(CornerBuilder.admissible(column) for column in columns)
                or self.rules.stationary(cells) != cells.keys()):
            return None
        return self._release(target, columns) or self._append(target) or self._one_pin(target, columns)

    def _columns(self, shape: Shape) -> tuple[tuple[str, ...], ...]:
        rows = (*shape.layers, *((EMPTY,) * 6,) * (5 - len(shape.layers)))
        return tuple(tuple(row[q] for row in rows) for q in range(3))

    def _scaffold(self, shape: Shape, left: tuple[str, ...], right: tuple[str, ...]) -> Shape:
        cells = self.rules.cells(shape)
        for q, column in ((5, left), (3, right)):
            cells.update({(z, q): mat for z, mat in enumerate(column)})
        result = self.rules.fold(cells)
        assert result is not None
        return result

    def _prepare(self, shape: Shape, left: tuple[str, ...], right: tuple[str, ...], seam: int) -> Recipe | None:
        """只提交已确认各自可剥离的半面，避免回到双向失败判定。"""
        padded = self._scaffold(shape, left, right)
        aligned = self.rules.rotate(padded, -seam)
        for start in (0, 3):
            cols = tuple(tuple(row[q] for row in aligned.layers) for q in range(start, start + 3))
            groups = tuple(_needs_neighbor(cols[1]))
            if not (_holds(cols[0], groups) or _holds(cols[2], groups)):
                return None
        return self.paired_halves(padded, seam)

    def _release(self, target: Shape, columns: tuple[tuple[str, ...], ...]) -> Recipe | None:
        """枚举保晶、保序的末刀前态，从另外一条切向装配两半。"""
        cells = self.rules.cells(target)
        fixed = {pos for pos, mat in cells.items() if mat[0] == "c"}
        blocked = ({(z + dz, q + dq) for z, q in fixed for dz, dq in ((1, 0), (-1, 0), (0, -1), (0, 1))}
                   - fixed)
        sources = []
        for q, goal in enumerate(columns):
            kinds = tuple(map(_kind, goal))
            forbidden = sum(1 << z for z in range(5) if (z, q) in blocked)
            labelled = []
            for source in _cut_columns(kinds, forbidden):
                surviving = iter(cell for cell in goal if cell != EMPTY and cell[0] != "c")
                labelled.append(tuple(goal[z] if (z, q) in fixed else mat if mat in (EMPTY, "cr")
                                      else next(surviving) for z, mat in enumerate(source)))
            sources.append(labelled)

        for middle in sources[1]:
            groups = tuple(_needs_neighbor(middle))
            for left, right in product(sources[0], sources[2]):
                seams = [seam for seam, side in ((2, left), (1, right)) if _holds(side, groups)]
                if not seams:
                    continue
                seed = (left, middle, right)
                core = self.rules.fold({(z, q): mat for q, column in enumerate(seed)
                                        for z, mat in enumerate(column) if mat != EMPTY})
                assert core is not None
                helpers = tuple(tuple("cr" if mat[0] == "c" and (z, q) not in fixed else "Cu"
                                      for z, mat in enumerate(seed[q])) for q in (0, 2))
                padded = self._scaffold(core, *helpers)
                if self.rules.cut(padded)[0] != target:
                    continue
                root = self._prepare(core, helpers[0], helpers[1], seams[0])
                if root is not None:
                    return self.builder.window(root, 0)
        return None

    def _prefixes(self, desired: dict[Position, str]) -> Iterator[tuple[Shape, dict[Position, str]]]:
        heights = [max((z + 1 for (z, col), mat in desired.items() if col == q and mat[0] == "c"), default=0)
                   for q in range(3)]
        cuts_by_column = [sorted({low, *(z + 1 for z, col in desired if col == q and z >= low)})
                          for q, low in enumerate(heights)]
        for cuts in product(*cuts_by_column):
            remaining = {pos: mat for pos, mat in desired.items() if pos[0] < cuts[pos[1]]}
            prefix = self.rules.fold(remaining)
            if prefix is None or remaining == desired:
                continue
            yield prefix, {pos: mat for pos, mat in desired.items() if pos not in remaining}

    def _append(self, target: Shape) -> Recipe | None:
        desired = self.rules.cells(target)
        for prefix, delta in self._prefixes(desired):
            missing = []
            for group in self.rules.groups(delta):
                if any(z == 0 or (z - 1, q) in desired for z, q in group):
                    continue
                choices = tuple(sorted((z, 5 if q == 0 else 3) for z, q in group
                                       if q in (0, 2) and delta[z, q] != PIN))
                if not choices:
                    break
                missing.append(choices)
            else:
                columns = self._columns(prefix)
                cells = self.rules.cells(prefix)
                stable = self.rules.stationary(cells) == cells.keys()
                root = self.corners.supported_half(prefix) if stable else None
                if stable and root is None:
                    root = self._release(prefix, columns)
                if root is not None and not missing:
                    return self.builder.append_noncrystal(root, target)
                result = self._append_with_scaffolding(prefix, delta, missing, root)
                if result is not None:
                    return result
        return None

    def _append_with_scaffolding(self, prefix: Shape, delta: dict[Position, str],
                                 missing: list[tuple[Position, ...]], root: Recipe | None) -> Recipe | None:
        columns = self._columns(prefix)
        groups = tuple(_needs_neighbor(columns[1]))
        seams = [seam for seam, side in ((2, 0), (1, 2)) if _holds(columns[side], groups)]
        if root is None and not seams:
            return None
        for lhs, rhs in product(range(6), repeat=2):
            left, right = ("Cu",) * lhs, ("Cu",) * rhs
            tops = {5: lhs - 1, 3: rhs - 1}
            added = dict(delta)
            for choices in missing:
                chosen = next(((z, q) for z, q in choices if tops[q] < z), None)
                if chosen is None:
                    break
                z, q = chosen
                added.update({(level, q): "Cu" for level in range(tops[q] + 1, z + 1)})
                tops[q] = z
            else:
                padded = self._scaffold(prefix, left, right)
                cells = self.rules.cells(padded)
                if self.rules.stationary(cells) != cells.keys():
                    continue
                if root is not None and (left or right):
                    outside = self.rules.fold({pos: mat for pos, mat in cells.items() if pos[1] >= 3})
                    assert outside is not None
                    pillar = self.builder.noncrystal(outside)
                    assert pillar is not None
                    prepared = self.builder.join(root, pillar, 0)
                else:
                    prepared = next((made for seam in seams if (made := self._prepare(prefix, left, right, seam)) is not None), None)
                if prepared is not None:
                    goal = self.rules.fold({**cells, **added})
                    assert goal is not None
                    result = self.builder.append_noncrystal(prepared, goal)
                    if result is not None:
                        return self.builder.window(result, 0)
        return None

    def _one_pin(self, target: Shape, columns: tuple[tuple[str, ...], ...]) -> Recipe | None:
        middle = tuple(map(_kind, columns[1]))
        raised = middle == (EMPTY, EMPTY, "Cu", EMPTY, "cr")
        dropped = middle == (EMPTY, "Cu", EMPTY, EMPTY, "cr")
        if not (raised or dropped) or any(columns[q][0] != PIN for q in (0, 2)):
            return None
        low = 0 if columns[0][2 if raised else 1] not in (EMPTY, PIN) else 2
        source = [column[1:] for column in columns]
        if dropped:
            source[low] = ("cr", *columns[low][1:3], EMPTY)
            source[1] = (EMPTY, columns[1][1], EMPTY, columns[1][4])
        prefix = self.rules.fold({(z, q): mat for q, column in enumerate(source)
                                  for z, mat in enumerate(column) if mat != EMPTY})
        assert prefix is not None
        full = prefix
        outer = 5 if low == 0 else 3
        if dropped:
            full = self.rules.fold({**self.rules.cells(prefix), **{(z, outer): "cr" for z in range(5)}})
            assert full is not None
        pushed = self.rules.pin(full)
        if pushed is None or self.rules.cut(pushed)[0] != target:
            return None
        root = self.corners.supported_half(prefix) or self._release(prefix, self._columns(prefix))
        if root is None:
            return None
        if dropped:
            tower = self.builder.column(("cr",) * 5, outer)
            assert tower is not None
            root = self.builder.join(root, tower, 0)
        return self.builder.window(self.builder.apply("pin", root), 0)
