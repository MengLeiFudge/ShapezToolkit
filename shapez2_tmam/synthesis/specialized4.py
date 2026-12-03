"""四象限五层 AC/BC 原型。用两份真半形、单层上料和至多两次尾针表达配方。"""

from dataclasses import dataclass, field
from itertools import product

from .corners import CornerBuilder
from .inverse import pin_families
from .physics import EMPTY, PIN, Rules, Shape
from .pin_constraints import pin_base_possible, pin_prefix_limits
from .prefix_closure import minimal_start, stack_predecessors
from .recipe import Builder
from .specialized4_patterns import candidates as lift_candidates
from .support import in_support_class

RULES = Rules(4, 5)
_HALVES = CornerBuilder(Builder(RULES))


@dataclass(frozen=True)
class Section:
    """一次结晶（可省）后，按顺序接入非晶单层 Hybrid。"""

    hybrid: tuple[Shape, ...] = ()
    fill: str | None = None

    def apply(self, lower: Shape) -> Shape:
        if self.fill is not None:
            lower = RULES.crystal(lower, self.fill)
        for upper in self.hybrid:
            if len(upper.layers) != 1 or any(part.startswith('c') for part in upper.layers[0]):
                raise ValueError('Hybrid 必须为单层无晶上料')
            built = RULES.stack(lower, upper)
            if built is None:
                raise ValueError('Hybrid 产生了空图形')
            lower = built
        return lower


@dataclass(frozen=True)
class Plan:
    """前后半面采用同一切向坐标，交换后转回目标坐标。段间各执行一次 Pin。"""

    front: Shape | None
    back: Shape | None
    cut: int
    sections: tuple[Section, ...]

    @property
    def pins(self) -> int:
        return len(self.sections) - 1

    @property
    def level(self) -> str:
        if self.pins:
            return 'I3' if self.pins == 1 else 'I4'
        if self.sections[0].fill is not None:
            return 'I2'
        return 'I1' if self.sections[0].hybrid else 'I0'

    def replay(self) -> Shape:
        if self.cut not in (0, 1) or not 1 <= len(self.sections) <= 3:
            raise ValueError('AC/BC 计划须含有效切向及一至三个加工段')
        for side, item in enumerate((self.front, self.back)):
            if item is not None and not _accepts(item, side):
                raise ValueError('swapOnly 下料不满足真半形判据')
        start = (RULES.swap(self.front, self.back)[0] if self.front is not None and self.back is not None
                 else self.front or self.back)
        if start is None:
            raise ValueError('swapOnly 没有公用下料')
        shape = self.sections[0].apply(RULES.rotate(start, self.cut))
        for section in self.sections[1:]:
            pushed = RULES.pin(shape)
            if pushed is None:
                raise ValueError('顶针产生了空图形')
            shape = section.apply(pushed)
        return shape


class _BudgetExhausted(Exception):
    pass


@dataclass
class Counters:
    """总数计切向、S 前缀、通过物理像的顶针族与展开成员。宽度取单节点最大直接候选数。"""

    attempts_total: int = 0
    attempts_width: int = 0
    by_kind: dict[str, int] = field(default_factory=dict)

    def record(self, kind: str, width: int, limit: int | None) -> None:
        if limit is not None and self.attempts_total >= limit:
            raise _BudgetExhausted
        self.attempts_total += 1
        self.by_kind[kind] = self.by_kind.get(kind, 0) + 1
        self.attempts_width = max(self.attempts_width, width)


@dataclass(frozen=True)
class SearchResult:
    status: str
    plan: Plan | None
    counts: Counters


def _accepts(part: Shape, side: int) -> bool:
    aligned = RULES.rotate(part, 2 * side)
    if any(cell != EMPTY for row in aligned.layers for cell in row[2:]):
        return False
    return _HALVES.accepts_half(aligned)


def _halves(target: Shape, cut: int) -> tuple[Shape | None, Shape | None] | None:
    aligned = RULES.rotate(target, -cut)
    cells = RULES.cells(aligned)
    front, back = (RULES.fold({pos: part for pos, part in cells.items() if pos[1] // 2 == side})
                   for side in range(2))
    if (front is not None and not _accepts(front, 0)) or (back is not None and not _accepts(back, 1)):
        return None
    return front, back


def _hybrid(lower: Shape, target: Shape) -> Section:
    cells = RULES.cells(lower)
    desired = RULES.cells(target)
    if any(desired.get(pos) != part for pos, part in cells.items()):
        raise RuntimeError('前缀改变了已保留格位')
    rows = [tuple(row[q] if (z, q) not in cells else EMPTY for q in range(4))
            for z, row in enumerate(target.layers)]
    return Section(tuple(Shape((row,)) for row in rows if any(part != EMPTY for part in row)))


def _direct(target: Shape, counts: Counters, limit: int | None, *, optional_top: bool = False) -> Plan | None:
    for cut in range(2):
        counts.record('closure', cut + 1, limit)
        prefix = minimal_start(RULES, target, cut, optional_top=optional_top)
        if prefix is None:
            continue
        halves = _halves(prefix, cut)
        if halves is None:
            raise RuntimeError('前缀闭包返回不满足半形判据的下料')
        if optional_top:
            fixed = RULES.cells(prefix)
            filled = RULES.fold({pos: part for pos, part in RULES.cells(target).items()
                                 if pos[0] < 4 or part.startswith('c') or pos in fixed})
            if filled is None:
                raise RuntimeError('可选顶层闭包产生了空模板')
            target = filled
        return Plan(*halves, cut, (_hybrid(prefix, target),))
    return None


def _tail(target: Shape, pins: int, counts: Counters, limit: int | None) -> Plan | None:
    limits = pin_prefix_limits(target)
    if min(limits) < 0 or not in_support_class(RULES, target, grounded=True):
        return None
    fronts = stack_predecessors(RULES, target, grounded=True, limits=limits)
    for prefix_number, pushed in enumerate(fronts, 1):
        counts.record('stack_prefix', prefix_number, limit)
        post = _hybrid(pushed, target)
        for family_number, family in enumerate(pin_families(RULES, pushed), 1):
            counts.record('pin_family', family_number, limit)
            top = tuple('cr' if family.top_crystals & (1 << q) else 'Cu' for q in range(4))
            template = Shape((*family.lower, top))
            previous = _direct(template, counts, limit, optional_top=True) if pins == 1 else None
            if pins == 2 and pin_base_possible(template) and in_support_class(
                    RULES, template, grounded=True, optional_top=True):
                for member_number, source in enumerate(family.members(RULES), 1):
                    counts.record('pin_member', member_number, limit)
                    previous = _tail(source, 1, counts, limit)
                    if previous is not None:
                        break
            if previous is not None:
                if RULES.pin(previous.replay()) != pushed:
                    raise RuntimeError('顶针族接受了物理输出不符的成员')
                return Plan(previous.front, previous.back, previous.cut, (*previous.sections, post))
    return None


def _pin_bound(target: Shape) -> int:
    layers = [z for z, row in enumerate(target.layers) if any(part.startswith('c') for part in row)]
    return min(layers[0], max(0, layers[-1] - 1), 2 if layers[-1] == 4 else 1) if layers else 0


def _guided_tail(target: Shape, pins: int, hints, counts: Counters, limit: int | None) -> Plan | None:
    for number, source in enumerate(lift_candidates(target, hints), 1):
        counts.record('hint_image', number, limit)
        if RULES.pin(source) != target:
            continue
        plan = (_direct(source, counts, limit) if pins == 1
                else _guided_tail(source, pins - 1, hints, counts, limit))
        if plan is not None:
            return Plan(plan.front, plan.back, plan.cut, (*plan.sections, Section()))
    return None


def solve(target: Shape, *, limit: int | None = None, hints=None) -> SearchResult:
    """确定性输出真实 AC/BC 配方。限额耗尽返回 pending，正式通用求解入口独立。"""
    counts = Counters()
    if limit is not None and limit < 0:
        raise ValueError('候选上限须非负')
    target = RULES.parse(target.to_key())
    if any(part == 'cu' for row in target.layers for part in row):
        return SearchResult('unknown', None, counts)
    columns = tuple(zip(*target.layers, strict=True))
    if not all(CornerBuilder.admissible(column) for column in columns) or not in_support_class(RULES, target):
        return SearchResult('unsolvable', None, counts)
    try:
        plan = None
        for cut in range(2):
            counts.record('raw_cut', cut + 1, limit)
            halves = _halves(target, cut)
            if halves is not None:
                plan = Plan(*halves, cut, (Section(),))
                break
        if plan is None:
            plan = _direct(target, counts, limit)
        # 在最后一针之后结晶会生成全满前缀，已由零尾针闭包覆盖。
        for pins in range(1, _pin_bound(target) + 1):
            if plan is not None:
                break
            plan = _guided_tail(target, pins, hints, counts, limit) if hints else None
            if plan is None:
                plan = _tail(target, pins, counts, limit)
    except _BudgetExhausted:
        return SearchResult('pending', None, counts)
    if plan is None:
        return SearchResult('unsolvable', None, counts)
    if plan.replay() != target:
        raise RuntimeError('AC/BC 配方复演未还原目标')
    return SearchResult('solved', plan, counts)


def column_words(height: int):
    """按列 A 剪枝，保留空列。Rust 普查也使用同一材料、层序和排序。"""
    if not 1 <= height <= 5:
        raise ValueError('普查高度须为 1 至 5 层')
    parts = EMPTY, 'Cu', PIN, 'cr'
    return tuple(i for i in range(1 << (2 * height)) if CornerBuilder.admissible(
        tuple(parts[i >> (2 * z) & 3] for z in range(height))))


def shape_from_columns(words: tuple[int, ...], height: int) -> Shape | None:
    """按五层结构位重建 Python 真值的输入，空底层及空中间层留在原位。"""
    if len(words) != 4:
        raise ValueError('结构编码须包含四列')
    parts = EMPTY, 'Cu', PIN, 'cr'
    return RULES.fold({(z, q): parts[word >> (z * 2) & 3] for z, q in product(range(height), range(4))
                       for word in (words[q],) if word >> (z * 2) & 3})
