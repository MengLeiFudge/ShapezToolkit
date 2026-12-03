"""惰性切割及顶针逆像，前态是否可制作由调用者判定。"""

from dataclasses import dataclass
from functools import lru_cache
from itertools import combinations, product
from typing import Iterator

from .corners import CornerBuilder
from .physics import EMPTY, PIN, Position, Rules, Shape
from .pin_constraints import pin_base_possible, pin_image_matches
from .pin_patterns import SOURCE_PATTERNS


@dataclass(frozen=True)
class PinFamily:
    """前四层和顶层晶体掩码相同的一组前态，族内一次顶针的输出相同。"""

    lower: tuple[tuple[str, ...], ...]
    top_crystals: int

    def members(self, rules: Rules) -> Iterator[Shape]:
        """先检查每列固定条件，再恢复顶层空/N/P；可制作性仍须有真实配方。"""
        if rules.quadrants != 4 or rules.height != 5:
            raise ValueError("顶针逆像族需要四象限五层配置")
        columns = [tuple(row[q] for row in self.lower) for q in range(rules.quadrants)]
        if any(not CornerBuilder.admissible((*column, "cr") if self.top_crystals & (1 << q) else column)
               for q, column in enumerate(columns)):
            return
        free = [q for q in range(rules.quadrants) if not self.top_crystals & (1 << q)]
        domains = [(EMPTY, "Cu", PIN) if self.lower[-1][q] != EMPTY else (EMPTY, "Cu") for q in free]
        for choices in product(*domains):
            top = ["cr" if self.top_crystals & (1 << q) else EMPTY for q in range(rules.quadrants)]
            for q, cell in zip(free, choices):
                top[q] = cell
            rows = (*self.lower, tuple(top))
            cells = {(z, q): cell for z, row in enumerate(rows)
                     for q, cell in enumerate(row) if cell != EMPTY}
            result = rules.fold(cells)
            if result is not None:
                yield result


def _sources_fit(sources: tuple[int, ...] | list[int], retained: list[tuple[int, str]],
                 forced: dict[int, str]) -> bool:
    """抬升后只能向下落，且保留N/P不能穿过同列保留晶体。"""
    return all(z <= r + 1 and not any(z <= crystal <= r for crystal in forced)
               for r, (z, _) in zip(sources, retained))


def pin_predecessors(rules: Rules, target: Shape) -> Iterator[Shape]:
    """按保留格的列内顺序生成候选，再以精确顶针结算核对结果。"""
    n, height = rules.quadrants, rules.height
    desired = rules.cells(target)
    if any(cell[0] == "c" for cell in target.layers[0]):
        return
    forced = {(z - 1, q): cell for (z, q), cell in desired.items() if cell[0] == "c"}
    forbidden = set(forced)
    for r, q in forced:
        forbidden.update(((r - 1, q), (r + 1, q), (r, (q - 1) % n), (r, (q + 1) % n)))

    candidates = []
    for q in range(n):
        surviving = {r: cell for (r, column), cell in forced.items() if column == q}
        new_pin = desired.get((0, q)) == PIN
        retained = [(z, row[q]) for z, row in enumerate(target.layers)
                    if row[q] != EMPTY and row[q][0] != "c" and not (z == 0 and new_pin)]
        available = [r for r in range(height - 1) if r not in surviving]
        columns = []
        for sources in combinations(available, len(retained)):
            if not _sources_fit(sources, retained, surviving):
                continue
            fixed = {**surviving, **{r: cell for r, (_, cell) in zip(sources, retained)}}
            domains = []
            for r in range(height):
                if r in fixed:
                    choices = (fixed[r],)
                else:
                    choices = (EMPTY, "Cu", PIN) if r == height - 1 else (EMPTY,)
                    if (r, q) not in forbidden:
                        choices = (*choices, "cr")
                if r == 0:
                    choices = tuple(cell for cell in choices if (cell != EMPTY) == new_pin)
                domains.append(choices)
            for column in product(*domains):
                if CornerBuilder.admissible(column):
                    columns.append(column)
        if not columns:
            return
        candidates.append(columns)

    if (n, height) == (6, 5):
        yield from _six_pin_predecessors(rules, target, candidates)
        return

    if n == 4:
        yield from _four_pin_predecessors(rules, target, candidates)
        return

    for columns in product(*candidates):
        source = rules.fold({(z, q): cell for q, column in enumerate(columns)
                             for z, cell in enumerate(column) if cell != EMPTY})
        if source is not None and rules.pin(source) == target:
            yield source


def _ordinary_landings(column: tuple[str, ...], retained: list[tuple[int, str]]) -> tuple[int, int]:
    """按来源层打包普通格的目标落高；针占保留序号，独立结算。"""
    width = (len(column) + 1).bit_length()
    field = (1 << width) - 1
    mask = landings = 0
    sources = (r for r, cell in enumerate(column) if cell != EMPTY and cell[0] != "c")
    for r, (z, cell) in zip(sources, retained):
        if cell != PIN:
            mask |= field << (r * width)
            landings |= z << (r * width)
    return mask, landings


def _adjacent_landings_match(profiles: tuple[tuple[int, int], ...]) -> bool:
    # 同行相邻普通格始终同组。删晶后，两格仍相粘，必须落到同一层。
    return all(not (mask & profiles[q - 1][0] & (landings ^ profiles[q - 1][1]))
               for q, (mask, landings) in enumerate(profiles))


def _four_pin_predecessors(rules: Rules, target: Shape,
                           candidates: list[list[tuple[str, ...]]]) -> Iterator[Shape]:
    """前缀与晶体顶盖相同的来源共用一次落点检查，保持来源枚举次序。"""
    top = rules.height - 1
    encoded = []
    for q, columns in enumerate(candidates):
        retained = [(z, row[q]) for z, row in enumerate(target.layers)
                    if row[q] != EMPTY and row[q][0] != "c" and not (z == 0 and row[q] == PIN)]
        encoded.append([(col, col[:-1], col[-1][0] == "c", _ordinary_landings(col[:-1], retained))
                        for col in columns])

    @lru_cache(maxsize=1024)
    def matches(lower: tuple[tuple[str, ...], ...], caps: int) -> bool:
        # 顶层普通格和针均被截去，顶盖只需保留参与融合删除的晶体。
        cells = {(z, q): cell for q, col in enumerate(lower) for z, cell in enumerate(col) if cell != EMPTY}
        cells.update({(top, q): "cr" for q in range(4) if caps & (1 << q)})
        representative = rules.fold(cells)
        return representative is not None and rules.pin(representative) == target

    for picked in product(*encoded):
        caps = sum(1 << q for q, (_, _, crystal_cap, _) in enumerate(picked) if crystal_cap)
        if (_adjacent_landings_match(tuple(entry[3] for entry in picked))
                and matches(tuple(entry[1] for entry in picked), caps)):
            source = rules.fold({(z, q): cell for q, entry in enumerate(picked)
                                 for z, cell in enumerate(entry[0]) if cell != EMPTY})
            if source is not None:
                yield source


def _six_pin_predecessors(rules: Rules, target: Shape,
                          candidates: list[list[tuple[str, ...]]]) -> Iterator[Shape]:
    caps_by_column: list[dict[tuple[str, ...], list[str]]] = []
    for columns in candidates:
        grouped: dict[tuple[str, ...], list[str]] = {}
        for column in columns:
            grouped.setdefault(column[:-1], []).append(column[-1])
        caps_by_column.append(grouped)

    top = rules.height - 1
    for lower in product(*caps_by_column):
        caps = [by_column[column] for by_column, column in zip(caps_by_column, lower)]
        allowed = sum(1 << q for q, choices in enumerate(caps) if "cr" in choices)
        fixed = {(z, q): cell for q, column in enumerate(lower)
                 for z, cell in enumerate(column) if cell != EMPTY}
        capped = {**fixed, **{(top, q): "cr" for q in range(rules.quadrants) if allowed & (1 << q)}}
        representative = rules.fold(capped)
        # 多删去的辅助晶体若能在较小顶盖下消失，提前删去保持落点。
        if representative is None or rules.pin(representative) != target:
            continue
        required = _required_cap_contacts(rules, fixed, allowed)
        for mask in range(allowed + 1):
            if mask & ~allowed or any(not (mask & contact) for contact in required):
                continue
            domains = [("cr",) if mask & (1 << q) else tuple(cell for cell in choices if cell != "cr")
                       for q, choices in enumerate(caps)]
            for cap in product(*domains):
                source = rules.fold({**fixed, **{(top, q): cell for q, cell in enumerate(cap) if cell != EMPTY}})
                if source is not None:
                    yield source


def pin_column(target: tuple[str, ...], keep_mask: int, crystal_mask: int) -> tuple[str, ...] | None:
    """由两个四位掩码恢复一列前四层；只判结构约束，不计算Pin物理。"""
    if len(target) != 5 or not 0 <= keep_mask < 16 or not 0 <= crystal_mask < 16:
        raise ValueError("顶针单列候选需要五格目标和两个0～15掩码")
    if target[0][0] == "c":
        return None
    new_pin = target[0] == PIN
    retained = [(z, cell) for z, cell in enumerate(target)
                if cell != EMPTY and cell[0] != "c" and not (z == 0 and new_pin)]
    sources = [r for r in range(4) if keep_mask & (1 << r)]
    if len(sources) != len(retained):
        return None
    forced = {z - 1: cell for z, cell in enumerate(target) if cell[0] == "c"}
    forced_mask = sum(1 << r for r in forced)
    if keep_mask & forced_mask or crystal_mask & (keep_mask | forced_mask):
        return None
    if not _sources_fit(sources, retained, forced):
        return None
    column = [forced.get(r, "cr" if crystal_mask & (1 << r) else EMPTY) for r in range(4)]
    for r, (_, cell) in zip(sources, retained):
        column[r] = cell
    result = tuple(column)
    if (result[0] != EMPTY) != new_pin or not CornerBuilder.admissible(result):
        return None
    return result


def _source_patterns(target: tuple[str, ...]) -> tuple[tuple[int, int], ...]:
    """按地面新针及保留NPC数量选固定模式桶；不生成目标图形。"""
    new_pin = target[0] == PIN
    count = sum(cell != EMPTY and cell[0] != "c" and not (z == 0 and new_pin)
                for z, cell in enumerate(target))
    return SOURCE_PATTERNS[int(new_pin)][count] if count <= 4 else ()


def pin_column_at(target: tuple[str, ...], slot: int) -> tuple[str, ...] | None:
    """二十槽直接选址，与电路共用来源模式；空余槽和不合结构的模式返回None。"""
    if len(target) != 5 or not 0 <= slot < 20:
        raise ValueError("顶针单列选址需要五格目标及0～19槽号")
    patterns = _source_patterns(target)
    if slot >= len(patterns):
        return None
    keep, crystals = patterns[slot]
    forced = sum(1 << (z - 1) for z, cell in enumerate(target) if z and cell[0] == "c")
    if forced & ~crystals:
        return None
    extra = crystals & ~forced
    if extra & ((forced << 1) | (forced >> 1)):
        return None
    return pin_column(target, keep, extra)


def _required_cap_contacts(rules: Rules, fixed: dict[Position, str], allowed: int) -> tuple[int, ...]:
    if not allowed:
        return ()
    deleted = []
    for group in rules.groups(fixed, fused=True):
        contacts = allowed & sum(1 << q for z, q in group if z == rules.height - 2)
        if contacts:
            deleted.append((group, contacts))
    if not deleted:
        return ()
    removed = set().union(*(group for group, _ in deleted))
    live = {(z + 1, q): cell for (z, q), cell in fixed.items() if (z, q) not in removed}
    live.update({(0, q): PIN for z, q in fixed if z == 0})
    stationary = rules.stationary(live)
    horizontal = {pos for pos in stationary if live[pos] != PIN}
    return tuple(contacts for group, contacts in deleted if any(
        (z, q) in stationary or (z + 1, (q - 1) % rules.quadrants) in horizontal
        or (z + 1, (q + 1) % rules.quadrants) in horizontal for z, q in group))


def pin_families(rules: Rules, target: Shape, *, check_output: bool = True) -> Iterator[PinFamily]:
    """生成覆盖全部可制作顶针前态结构的候选族，默认每族先检查一次正向 Π。

    目标保留格的标签逐格恢复；最终消失的辅助晶体用红色，顶层删除的
    普通块用 Cu。它们的具体标签不影响可制作性的结构判定。
    各列先约束保留格和可放置的辅助晶体。相邻普通格落高冲突的组合跳过精确Π检查。
    返回成员未必可制作；族耗尽只表示不存在可制作的顶针前态。
    族内空/N/P 顶盖不能相互替代来证明可制作性；每个成员须另找配方。
    check_output=False 用静止集合及块支撑精确匹配物理输出；调用者仍须取得前态制造证书。
    不保存整个候选集，不调用全图可制作判定，也不隐式接受递归环。
    """
    if rules.quadrants != 4 or rules.height != 5:
        raise ValueError("此逆像生成器当前限定四象限五层")
    if any(cell[0] == "c" for cell in target.layers[0]):
        # 顶针输出底层只有补针和下落的普通格，晶体不可能停在第零行。
        return
    if not pin_base_possible(target):
        return
    height = rules.height - 1
    forced_masks = tuple(sum(1 << r for r, row in enumerate(target.layers[1:]) if row[q][0] == "c")
                         for q in range(4))
    columns = []
    for q in range(rules.quadrants):
        # Shape省略空顶层；选址仍按五个原层位工作。
        target_column = tuple(target.layers[z][q] if z < len(target.layers) else EMPTY for z in range(5))
        forbidden = (forced_masks[(q - 1) % 4] | forced_masks[(q + 1) % 4]) & ~forced_masks[q]
        retained = [(z, cell) for z, cell in enumerate(target_column)
                    if cell != EMPTY and cell[0] != "c" and not (z == 0 and cell == PIN)]
        candidates = []
        for slot in range(len(_source_patterns(target_column))):
            column = pin_column_at(target_column, slot)
            if column is None or any(forbidden & (1 << r) and cell[0] == "c"
                                     for r, cell in enumerate(column)):
                continue
            sources = [(r, cell) for r, cell in enumerate(column) if cell != EMPTY and cell[0] != "c"]
            # 邻列强制C必静止；与它横向粘连的N不能降低目标落点，P不粘连。
            if any(forbidden & (1 << r) and cell != PIN and z < r + 1
                   for (r, cell), (z, _) in zip(sources, retained)):
                continue
            capped = not (forced_masks[q] & 8) and CornerBuilder.admissible((*column, "cr"))
            cells = tuple((z, cell) for z, cell in enumerate(column) if cell != EMPTY)
            candidates.append((column, _ordinary_landings(column, retained), capped, cells))
        if not candidates:
            return
        columns.append(candidates)

    for picked in product(*columns):
        if not _adjacent_landings_match(tuple(entry[1] for entry in picked)):
            continue
        allowed_mask = sum(1 << q for q, entry in enumerate(picked) if entry[2])
        lower = tuple(tuple(picked[q][0][z] for q in range(rules.quadrants)) for z in range(height))
        cells = {(z, q): cell for q, entry in enumerate(picked) for z, cell in entry[3]}
        cells.update({(height, q): "cr" for q in range(rules.quadrants) if allowed_mask & (1 << q)})
        representative = rules.fold(cells)
        if representative is None:
            continue
        possible = (rules.pin(representative) == target if check_output
                    else pin_image_matches(rules, lower, allowed_mask, target))
        if not possible:
            continue
        fixed = {(z, q): cell for q, entry in enumerate(picked) for z, cell in entry[3]}
        contacts = _required_cap_contacts(rules, fixed, allowed_mask)
        for mask in range(allowed_mask, -1, -1):
            if not mask & ~allowed_mask and all(mask & need for need in contacts):
                yield PinFamily(lower, mask)


@dataclass(frozen=True)
class CutFamily:
    """保留侧固定、晶体融合删除效果固定的一族完整切割输入。"""

    retained: Shape
    deleted: tuple[frozenset[Position], ...]

    def members(self, rules: Rules) -> Iterator[Shape]:
        """生成满足各融合组删除/保护约束的另一半；不替代前态可制作判定。"""
        if rules.quadrants != 4 or rules.height != 5:
            raise ValueError("切割逆像族需要四象限五层配置")
        fixed = rules.cells(self.retained)
        groups = rules.groups(fixed, fused=True)
        dropped = [(z, q) for z in range(rules.height)
                   for q in range(rules.quadrants // 2, rules.quadrants)]
        for values in product((EMPTY, "Cu", PIN, "cr"), repeat=len(dropped)):
            outside = dict(zip(dropped, values))
            valid = True
            for group in groups:
                touched = any(outside.get((z, (q + direction) % rules.quadrants), EMPTY)[0] == "c"
                              for z, q in group for direction in (-1, 1))
                if touched != (frozenset(group) in self.deleted):
                    valid = False
                    break
            if valid:
                cells = dict(fixed)
                cells.update({pos: cell for pos, cell in outside.items() if cell != EMPTY})
                result = rules.fold(cells)
                assert result is not None
                yield result


def cut_families(rules: Rules, target: Shape) -> Iterator[CutFamily]:
    """反推标准前半输出，按保留侧融合分量的删除效果合并候选输入。

    保留晶体不移动；N/P 按列保序，原位高度至少等于目标高度；剩余
    保留侧源格为空或消失的晶体。被切掉半面只通过晶体跨界融合影响
    输出，因此每个可触边晶体分量只需枚举删除/保留两种物理效果。
    返回的族覆盖全部真实可制作前态结构，但族成员本身未获制造证明。
    """
    if rules.quadrants != 4 or rules.height != 5:
        raise ValueError("此逆像生成器当前限定四象限五层")
    half = rules.quadrants // 2
    if any(cell != EMPTY for row in target.layers for cell in row[half:]):
        raise ValueError("切割逆像目标必须只占索引前半；其他方向先旋转到标准方向")
    columns: list[list[tuple[str, ...]]] = []
    for q in range(half):
        forced = {z: row[q] for z, row in enumerate(target.layers) if row[q][0] == "c"}
        retained = [(z, row[q]) for z, row in enumerate(target.layers)
                    if row[q] != EMPTY and row[q][0] != "c"]
        candidates = []
        for sources in combinations(range(rules.height), len(retained)):
            if any(r in forced or z > r for r, (z, _) in zip(sources, retained)):
                continue
            cells = dict(forced)
            cells.update({r: cell for r, (_, cell) in zip(sources, retained)})
            free = [r for r in range(rules.height) if r not in cells]
            for values in product((EMPTY, "cr"), repeat=len(free)):
                column = [cells.get(r, EMPTY) for r in range(rules.height)]
                for r, cell in zip(free, values):
                    column[r] = cell
                candidates.append(tuple(column))
        if not candidates:
            return
        columns.append(candidates)
    target_cells = rules.cells(target)
    for selected in product(*columns):
        cells = {(z, q): selected[q][z] for z in range(rules.height) for q in range(half)
                 if selected[q][z] != EMPTY}
        source = rules.fold(cells)
        if source is None:
            continue
        groups = rules.groups(cells, fused=True)
        # 含目标晶体的分量不能删除；其余分量均有保留侧外边界可触及。
        removable = [group for group in groups
                     if not any(target_cells.get(pos, EMPTY)[0] == "c" for pos in group)]
        for flags in product((False, True), repeat=len(removable)):
            deleted = tuple(frozenset(group) for group, remove in zip(removable, flags) if remove)
            vanished = set().union(*deleted)
            live = {pos: cell for pos, cell in cells.items() if pos not in vanished}
            if rules.collapse(live) == target:
                yield CutFamily(source, deleted)
