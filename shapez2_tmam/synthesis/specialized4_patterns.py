"""从已验证的顶针边提取局部来源位。词条只描述一列，候选须经整图复演。"""

from collections import defaultdict
from itertools import product

from .corners import CornerBuilder
from .inverse import pin_column
from .physics import EMPTY, PIN, Rules, Shape
from .support import in_support_class

_RULES = Rules(4, 5)
_PARTS = (EMPTY, 'Cu', PIN, 'cr')


def _columns(shape: Shape) -> tuple[tuple[str, ...], ...]:
    rows = (*shape.layers, *((EMPTY,) * 4,) * (5 - len(shape.layers)))
    return tuple(tuple(row[q] for row in rows) for q in range(4))


def _material(part: str) -> int:
    return 0 if part == EMPTY else 2 if part == PIN else 3 if part.startswith('c') else 1


def _word(column: tuple[str, ...]) -> int:
    return sum(_material(part) << (2 * z) for z, part in enumerate(column))


def canonical(shape: Shape) -> tuple[Shape, int]:
    """取最小结构旋转，保留标签以及从原方向到代表元的顺时针转数。"""
    columns = tuple(map(_word, _columns(shape)))
    turns = min(range(4), key=lambda turn: columns[-turn:] + columns[:-turn])
    return _RULES.rotate(shape, turns), turns


def mine(edges):
    """按 C4 归一后汇总可复用的局部输出，不存完整目标词。"""
    by_column = defaultdict(set)
    for source, pushed in edges:
        if (not all(CornerBuilder.admissible(column) for column in _columns(source))
                or not in_support_class(_RULES, source, grounded=True)
                or _RULES.pin(source) != pushed):
            raise ValueError('来源词需要满足列 A 与 G 的可制作前态及其真实顶针像')
        aligned, turns = canonical(pushed)
        before = _RULES.rotate(source, turns)
        for needed, own in zip(_columns(aligned), _columns(before), strict=True):
            keep = sum(1 << z for z, part in enumerate(own[:4]) if _material(part) in (1, 2))
            extra = sum(1 << z for z, part in enumerate(own[:4])
                        if part.startswith('c') and not needed[z + 1].startswith('c'))
            candidate = pin_column(needed, keep, extra)
            if candidate is None or _word(candidate) != _word(own[:4]):
                raise RuntimeError('局部来源词未还原训练用的列')
            by_column[_word(needed)].add((keep, extra, _material(own[-1])))
    return {key: tuple(sorted(values)) for key, values in sorted(by_column.items())}


def candidates(target, hints, *, cap=24):
    """恢复原色源形。每个组合消耗一个上限名额，物理像检查由调用方计数。"""
    aligned, turns = canonical(target)
    options = []
    combinations = 1
    for column in _columns(aligned):
        possible = []
        for keep, extra, cap_part in hints.get(_word(column), ()):
            before = pin_column(column, keep, extra)
            if before is not None:
                possible.append((*before, _PARTS[cap_part]))
        if not possible:
            return
        combinations *= len(possible)
        if combinations > cap:
            return
        options.append(possible)
    for chosen in product(*options):
        cells = {(z, q): part for q, column in enumerate(chosen) for z, part in enumerate(column) if part != EMPTY}
        source = _RULES.fold(cells)
        if source is not None:
            yield _RULES.rotate(source, -turns)
