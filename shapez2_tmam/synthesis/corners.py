"""角构造、两列半形与宽半面的逐列脚手架。"""

from .column_rules import column_admissible
from .half_support import half_support_row
from .physics import EMPTY, PIN, Position, Shape
from .recipe import Builder, Recipe
from .supported_column import SupportedColumnBuilder, gaps, supported_column


def _material(cell: str) -> int:
    return 0 if cell == EMPTY else 2 if cell == PIN else 3 if cell[0] == "c" else 1


class CornerBuilder:
    """制造主列及相邻N/P助手，再以外向两角制造指定的稳定两列目标。"""

    def __init__(self, builder: Builder):
        rules = builder.rules
        if rules.quadrants < 4:
            raise ValueError("角构造需要至少四象限")
        self.builder = builder
        self.rules = builder.rules

    @staticmethod
    def admissible(cells: tuple[str, ...]) -> bool:
        """检查针前缀、晶体间隙及独立针的直接支撑这些列内必要条件。"""
        if len(cells) <= 5:
            materials = tuple(_material(cell) for cell in cells)
            return column_admissible(*(materials + (0,) * (5 - len(cells))))
        prefix = True
        outside_pin = False
        below = EMPTY
        lower = -1
        ordinary = 0
        gap = False
        for z, cell in enumerate(cells):
            if cell == PIN:
                if z and cells[z - 1] == EMPTY:
                    return False
                outside_pin |= not prefix
            else:
                prefix = False
            if cell[0] == "c":
                if outside_pin:
                    return False
                if z and cells[z - 1] == EMPTY and (below in (EMPTY, PIN) or below[0] == "c"):
                    return False
                if lower >= 0 and gap and (ordinary < 2 or cells[lower + 1] == EMPTY):
                    return False
                lower, ordinary, gap = z, 0, False
            elif cell == EMPTY:
                gap = True
            elif cell != PIN:
                ordinary += 1
            if cell != EMPTY:
                below = cell
        return True

    def accepts_half(self, target: Shape) -> bool:
        """检查q0/q1两列的A条件与稳定性；循环支撑也算直接阻挡。"""
        if any(cell != EMPTY for row in target.layers for cell in row[2:]):
            raise ValueError("两列判据只接受q0/q1；其他方向先旋转")
        if any(not self.admissible(tuple(row[q] for row in target.layers)) for q in (0, 1)):
            return False
        return self.stable_half(tuple(row[:2] for row in target.layers))

    @staticmethod
    def stable_half(rows: tuple[tuple[str, ...], ...], *, supported_column: int | None = None) -> bool:
        """扫描两列的组支撑；可指定某列外侧另有一根等高的完整N柱。"""
        if not rows or any(len(row) != 2 for row in rows):
            raise ValueError("半形稳定性需要非空的两列原层位网格")
        if supported_column not in (None, 0, 1):
            raise ValueError("外侧N柱只能支撑两列中的0或1")
        encoded = tuple((_material(a), _material(b)) for a, b in rows)
        lower = (0, 0)
        supported = False
        for z, row in enumerate(encoded):
            continues = z + 1 < len(encoded) and any(
                cell == 3 and upper == 3 for cell, upper in zip(row, encoded[z + 1]))
            side = supported_column is not None and row[supported_column] in (1, 3)
            status = half_support_row(*lower, *row, supported, z == 0, continues, side)
            if status < 0:
                return False
            supported = status == 1
            lower = row
        return True

    _gaps = staticmethod(gaps)

    @staticmethod
    def helper(cells: tuple[str, ...]) -> tuple[str, ...]:
        """生成与主列等高的助手，悬空落点公式适用于五层以内。"""
        helper = ["Cu"] * len(cells)
        for r, m in CornerBuilder._gaps(cells):
            if m and cells[m - 1] == EMPTY:
                if len(cells) > 5:
                    raise ValueError("四象限悬空落点的助手公式适用于五层以内")
                return (PIN,) + ("Cu",) * m + (PIN,) * (r - m - 1) + ("Cu",) * (len(cells) - r)
            helper[r - 1] = PIN
        return tuple(helper)

    def _shape(self, main: tuple[str, ...], helper: tuple[str, ...], near: int) -> Shape:
        """主列固定为q0，助手放在指定相邻列，保留空底层。"""
        cells = {(z, q): cell for q, column in ((0, main), (near, helper))
                 for z, cell in enumerate(column) if cell != EMPTY}
        shape = self.rules.fold(cells)
        assert shape is not None
        return shape

    def build(self, cells: tuple[str, ...], quadrant: int, direction: int) -> Recipe | None:
        """制造指定列及相邻支柱。四象限六层起使用纯普通支柱。"""
        n, height = self.rules.quadrants, self.rules.height
        if not 0 <= quadrant < n or direction not in (-1, 1) or len(cells) > height:
            raise ValueError("角构造需要合法象限、相邻方向±1和不超过高度上限的列")
        cells = cells + (EMPTY,) * (height - len(cells))
        if all(cell == EMPTY for cell in cells) or "cu" in cells or not self.admissible(cells):
            return None
        if n >= 6:
            result = self._release_corner(cells, direction % n)
            return self.builder.apply("rotate", result, parameter=quadrant)
        near = direction % 4
        if height > 5:
            if not supported_column(cells):
                return None
            result = SupportedColumnBuilder(self.builder, near).build(cells)
        elif any(m and cells[m - 1] == EMPTY for _, m in self._gaps(cells)):
            result = self._pin_corner(cells, near)
        else:
            result = self._simple_corner(cells, near)
        return self.builder.apply("rotate", result, parameter=quadrant) if result is not None else None

    def pair(self, target: Shape) -> Recipe | None:
        """制造只占q0/q1的稳定目标，允许目标助手含C及含针支撑环。"""
        if not self.accepts_half(target) or any(cell == "cu" for row in target.layers for cell in row):
            return None
        preimage = target
        if self.rules.quadrants == 4 and self.rules.height > 5:
            preimage = self._pair_preimage(target)
            if preimage is None:
                return None
        prepared = []
        for q in (0, 1):
            column = tuple(row[q] for row in preimage.layers)
            if all(cell == EMPTY for cell in column):
                continue
            recipe = self.build(column, q, -1 if q == 0 else 1)
            if recipe is None:
                raise RuntimeError("两列目标满足判据，但未生成角制造证书")
            prepared.append(recipe)
        half = self.rules.quadrants // 2
        source = prepared[0] if len(prepared) == 1 else self.builder.join(prepared[0], prepared[1], 1 - half)
        result = self.builder.window(source, 0)
        if half > 2:
            result = self.builder.window(result, 2 - half)
        if result.result != target:
            raise RuntimeError("两列角制造证书与通过判据的目标不一致")
        return result

    def _pair_preimage(self, target: Shape) -> Shape | None:
        """带柱列失败时，只试较低最高晶体组下方的双格逆提升。"""
        columns = tuple(zip(*(row[:2] for row in target.layers)))
        if all(supported_column(column) for column in columns):
            return target
        heights = [max((z for z, cell in enumerate(column) if cell[0] == "c"), default=-1)
                   for column in columns]
        if min(heights) < 0 or heights[0] == heights[1]:
            return None
        q = heights.index(min(heights))
        cells = self.rules.cells(target)
        group = next(group for group in self.rules.groups(cells) if (heights[q], q) in group)
        base = min(z for z, _ in group)
        old = max((z for z, _ in cells if z < base), default=-1)
        if old < 0 or old + 1 >= base or any(cell in (EMPTY, PIN) or cell[0] == "c" for cell in target.layers[old][:2]):
            return None
        for q in (0, 1):
            cells[base - 1, q] = cells.pop((old, q))
        source = self.rules.fold(cells)
        assert source is not None
        for column in zip(*(row[:2] for row in source.layers)):
            if not self.admissible(column) or not supported_column(column):
                return None
        return source if self.rules.collapse(cells) == target else None

    def supported_half(self, target: Shape) -> Recipe | None:
        """逐列转交支撑，六象限四层还处理两端均无法剥离的半形。"""
        n, height = self.rules.quadrants, self.rules.height
        half = n // 2
        if n < 6 or any(cell != EMPTY for row in target.layers for cell in row[half:]):
            raise ValueError("脚手架半形需要至少六象限，且仅占标准前半面")
        if any(cell == "cu" for row in target.layers for cell in row):
            return None
        if any(not self.admissible(tuple(row[q] for row in target.layers)) for q in range(half)):
            return None
        cells = self.rules.cells(target)
        if self.rules.stationary(cells) != cells.keys():
            return None
        for edge, direction, outside, start in ((0, -1, half, 1 - half), (half - 1, 1, n - 1, half - 1)):
            goal = target
            stages = []
            support = None
            # 固定方向每次去掉一根原目标列，并在另一端补N柱；至多half次后不再含C。
            for _ in range(half + 1):
                cells = self.rules.cells(goal)
                if stages:
                    if n == 6:
                        rows = tuple(row[:2] if direction == -1 else row[1:3] for row in goal.layers)
                        stable = self.stable_half(rows, supported_column=1 if direction == -1 else 0)
                    else:
                        stable = self.rules.stationary(cells) == cells.keys()
                    if not stable:
                        break
                if not any(cell[0] == "c" for cell in cells.values()):
                    support = self.builder.noncrystal(goal)
                    if support is None:
                        raise RuntimeError("静止的无晶体脚手架未生成逐层制造证书")
                    break
                stages.append(goal)
                scaffold = self.rules.fold({**{pos: cell for pos, cell in cells.items() if pos[1] != edge},
                                            **{(z, outside): "Cu" for z in range(height)}})
                assert scaffold is not None
                goal = self.rules.rotate(scaffold, direction)
            if support is None:
                continue
            for original in reversed(stages):
                support = self.builder.apply("rotate", support, parameter=-direction)
                column = tuple(row[edge] for row in original.layers)
                if any(cell != EMPTY for cell in column):
                    main = self.build(column, edge, direction)
                    if main is None:
                        raise RuntimeError("通过列A的脚手架边列未生成通用角证书")
                    support = self.builder.join(main, support, start)
                support = self.builder.window(support, 0)
                if support.result != original:
                    raise RuntimeError("半形及脚手架通过支撑条件，但去助手后没有得到目标")
            return support
        if (n, height) == (6, 4):
            return self._four_layer_half(target)
        return None

    def _four_layer_half(self, target: Shape) -> Recipe | None:
        """补齐双向剥离失败时的追加与两种末刀释放。"""
        rows = target.layers
        assert len(rows) == 4
        low = 0 if rows[1][0] not in (EMPTY, PIN) else 2
        high = 2 - low
        top_crystal = rows[3][1][0] == "c"
        low_clear = rows[1][low][0] != "c" and rows[2][low][0] != "c"
        if not top_crystal and rows[3][high][0] != "c":
            cells = self.rules.cells(target)
            del cells[3, 1], cells[3, high]
            prefix = self.rules.fold(cells)
            assert prefix is not None
            source = self.supported_half(prefix)
            assert source is not None
        elif top_crystal and low_clear and rows[2][high] == PIN:
            source = self._cut_lower_pair(target, low, high)
        elif not top_crystal and (low_clear or _material(rows[2][low]) == 1):
            source = self._cut_top_helper(target, low, high)
        else:
            return None
        result = self.builder.append_noncrystal(source, target)
        if result is None:
            raise RuntimeError("四层半形释放或逐层追加后未取得目标")
        return result

    def _cut_top_helper(self, target: Shape, low: int, high: int) -> Recipe:
        """拼入高侧前由低侧顶晶支撑中列，末刀沿外缘删去该顶晶。"""
        cells = {pos: cell for pos, cell in self.rules.cells(target).items() if pos[1] != high}
        if (2, low) not in cells or cells[2, low] == PIN:
            cells[2, low] = "cr"
        cells[3, low] = "cr"
        outside = (2 * low - 1) % self.rules.quadrants
        cells.update({(z, outside): "cr" if z == 3 else "Cu" for z in range(4)})
        return self._cut_prepared_half(target, cells, high, outside if low == 0 else 1)


    def _cut_lower_pair(self, target: Shape, low: int, high: int) -> Recipe:
        """撤去外侧普通柱，使抬高的普通双格落到低侧地面格上。"""
        rows = target.layers
        outside = (2 * low - 1) % self.rules.quadrants
        start = outside if low == 0 else 1
        cells = {(z, outside): "Cu" for z in range(4)}
        cells.update({(0, low): rows[0][low], (2, low): rows[1][low],
                      (2, 1): rows[1][1], (3, 1): rows[3][1]})
        return self._cut_prepared_half(target, cells, high, start)

    def _cut_prepared_half(self, target: Shape, cells: dict[Position, str], high: int, start: int) -> Recipe:
        """交换独立紧柱，再沿目标半形外缘去掉临时助手。"""
        padded = self.rules.fold(cells)
        assert padded is not None
        prepared = self.supported_half(self.rules.rotate(padded, -start))
        other = self.builder.column(tuple(row[high] for row in target.layers), high)
        assert prepared is not None and other is not None
        prepared = self.builder.apply("rotate", prepared, parameter=start)
        return self.builder.window(self.builder.join(prepared, other, start), 0)


    def _release_corner(self, cells: tuple[str, ...], helper: int) -> Recipe:
        """三列保留、外列触发删除；近支撑的高度同时决定所有N的落点。"""
        n, height = self.rules.quadrants, self.rules.height
        top = max((z for z, cell in enumerate(cells) if cell[0] == "c"), default=-1)
        source = list(cells)
        fixed = ["Cu"] * height
        moves = {}
        for r, m in self._gaps(cells):
            source[r - 1], source[m] = cells[m], EMPTY
            moves[r - 1] = m
            fixed[r - 1] = PIN

        # 每个牺牲C区间只生成删除掩码；移动N的近柱保留到目标落点下方。
        anchor = ["Cu"] * height
        z = 0
        while z <= top:
            if source[z] != EMPTY:
                z += 1
                continue
            start = z
            while z <= top and source[z] == EMPTY:
                source[z] = "cr"
                z += 1
            bottom = moves.get(z, z - 1)
            assert start <= bottom < z
            anchor[bottom:z] = ["cr"] * (z - bottom)

        prepared = self.builder.crystal_prefixes(self._shape(tuple(source), tuple(fixed), helper))
        temporary, trigger = (-helper) % n, (-2 * helper) % n
        shape = self.rules.fold({(z, q): cell for q in (temporary, trigger) for z, cell in enumerate(anchor)})
        assert shape is not None
        support = self.builder.independent_columns(shape)
        if prepared is None or support is None:
            raise RuntimeError("通过列条件A的角未生成连续前缀及支撑柱")
        half = n // 2
        start = 0 if helper == 1 else 1 - half
        release_start = -1 if helper == 1 else 2 - half
        result = self.builder.join(prepared, support, start)
        result = self.builder.window(result, release_start)
        result = self.builder.window(result, start)
        if result.result != self._shape(cells, tuple(fixed), helper):
            raise RuntimeError("三列释放的角产物与目标列及N/P助手不一致")
        return result

    def _simple_corner(self, cells: tuple[str, ...], near: int) -> Recipe | None:
        """在 N 隔断间填辅助晶体，必要时将一格 N 的来源提高到间隙顶端。"""
        top = max((z for z, cell in enumerate(cells) if cell[0] == "c"), default=-1)
        helper = self.helper(cells)
        if top < 0:
            return self.builder.noncrystal(self._shape(cells, helper, near))
        source = list(cells)
        for z, lower in self._gaps(cells):
            if lower < 0 or (lower and cells[lower - 1] == EMPTY):
                return None
            source[z - 1], source[lower] = cells[lower], EMPTY
        deleted = {z for z in range(top + 1) if source[z] == EMPTY}
        for z in deleted:
            source[z] = "cr"
        retained = self._shape(tuple(source), helper, near)
        groups = self.rules.groups(self.rules.cells(retained), fused=True)
        if any(any(q == 0 and z in deleted for z, q in group)
               and any(q == 0 and cells[z][0] == "c" for z, q in group) for group in groups):
            return None
        prepared = self.builder.crystal_prefixes(retained)
        if prepared is None:
            return None
        start = 0 if near == 1 else 3
        if deleted:
            far = (4 - near) % 4
            support = self.builder.column(tuple("cr" if z in deleted else "Cu" for z in range(self.rules.height)), far)
            assert support is not None
            prepared = self.builder.join(prepared, support, start)
            prepared = self.builder.window(prepared, start)
        expected = self._shape(cells, helper, near)
        return prepared if prepared.result == expected else None

    def _pin_corner(self, cells: tuple[str, ...], near: int) -> Recipe | None:
        """五层以内由间隙上端r和落点m生成顶破原料。"""
        height = self.rules.height
        far = (4 - near) % 4
        start = 0 if near == 1 else 3
        opposite_start = 3 if near == 1 else 0
        r, m = next((r, m) for r, m in self._gaps(cells) if m and cells[m - 1] == EMPTY)
        top = max(z for z, cell in enumerate(cells) if cell[0] == "c")
        main = [EMPTY] * top
        for z, cell in enumerate(cells):
            if cell[0] == "c":
                main[z - 1] = cell
        main[r - 2] = cells[m]
        # 五层以内更低的目标格至多为地面N/P。
        if cells[0] == PIN:
            main[:r - 2] = ["cr"] * (r - 2)
        elif cells[0] != EMPTY:
            main[r - 3] = cells[0]
        anchor = ("Cu",) * (m - 1) + ("cr",) * (r - m - 1) + ("Cu",)
        bottom = next(z for z, cell in enumerate(main) if cell != EMPTY)
        full = tuple("cr" if z < bottom else cell for z, cell in enumerate(main))
        initial = self.rules.cells(self._shape(full, ("Cu",) * height, near))
        initial.update({(z, far): "cr" if z < bottom else "Cu" for z in range(height)})
        shape = self.rules.fold(initial)
        assert shape is not None
        source = self.builder.independent_columns(shape)
        assert source is not None
        source = self.builder.window(source, start)
        support = self.builder.column(("Cu",) * height, far)
        fixed = self.builder.column(anchor, near)
        assert support is not None and fixed is not None
        source = self.builder.join(source, support, start)
        source = self.builder.window(source, opposite_start)
        source = self.builder.join(source, fixed, opposite_start)
        source = self.builder.window(source, start)
        complement = {(z, 2): "cr" for z in range(height)}
        complement.update({(z, far): cell for z, cell in enumerate((PIN,) * (r - 1) + ("Cu",))})
        shape = self.rules.fold(complement)
        assert shape is not None
        support = self.builder.independent_columns(shape)
        assert support is not None
        source = self.builder.join(source, support, start)
        source = self.builder.apply("pin", source)
        for z in range(m + 1, height):
            row = [EMPTY] * 4
            row[near] = PIN if z < r else "Cu"
            if z > top:
                row[0] = cells[z]
            source = self.builder.apply("stack", source, self.builder.base(tuple(row)))
        source = self.builder.window(source, start)
        return source if source.result == self._shape(cells, self.helper(cells), near) else None
