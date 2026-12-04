"""用 Python 物理真值核对四象限五层专用求解器与 Rust 零尾针普查。"""

import argparse
import json
import subprocess
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import ceil
from pathlib import Path
from random import Random
from time import perf_counter

from .construct import Constructor
from .physics import EMPTY, PIN
from .prefix_closure import minimal_start
from .solver4 import Solver4
from .specialized4 import RULES, Plan, Section, _halves, _hybrid, column_words, shape_from_columns, solve
from .specialized4_patterns import canonical, mine
from .support import in_support_class

WITNESSES = {
    'raw': 'Cu------',
    'ordinary_hybrid': 'Cu------:CuCuCuCu',
    'mari_air_gap': 'CuCu----:--------:crCu----:crP-----:crCu----',
    'one_pin_a': 'CuP-P-P-:--Cu--P-:--P---P-:------P-:crCu--Cu',
    'one_pin_b': 'CuP-P-P-:----P-cr:------P-:------P-:crCu--Cu',
    'two_pin': '--P-P---:--P-P---:--CuCu--:Cucr----:cr----Cu',
    'reject_floating_crystal': '--------:cr------',
    'labeled': 'CrSw----:cbRy----:cbP-----:cbWm----',
    'unconfirmed_color': 'cucu----',
}
_PREDICATES = ('ground_full', 'empty_intermediate_row', 'lower_crystal')


def zero_truth(shape, constructor):
    """原样两半用已有构造验真，其余直接核对完整零尾针闭包。"""
    if shape is None or constructor.check_target(shape) is not None:
        return 'rejected', (False, False)
    constructor.halves.clear()
    for cut in range(2):
        if constructor.paired_halves(shape, cut) is not None:
            return 'I0', (False, False)
    seams = tuple(minimal_start(RULES, shape, cut) is not None for cut in range(2))
    return ('I1' if any(seams) else 'residual'), seams


def _features(shape):
    material = lambda p: 0 if p == EMPTY else 2 if p == PIN else 3 if p.startswith('c') else 1
    key = tuple(map(material, shape.layers[-1]))
    values = (all(part != EMPTY for part in shape.layers[0]),
              any(all(part == EMPTY for part in row) for row in shape.layers[1:-1]),
              any(part.startswith('c') for row in shape.layers[:-1] for part in row))
    return key, values


def mine_priority(truth):
    """为固定顶部行和具名谓词找最短优先规则。覆盖口径限于输入真值语料。"""
    buckets = defaultdict(dict)
    for shape, (cut0, cut1) in truth:
        key, values = _features(shape)
        buckets[key].setdefault(values, set()).add((cut0, cut1))
    rows = []
    for key, assignments in sorted(buckets.items()):
        wanted = [values for values, outcome in sorted(assignments.items()) if (False, True) in outcome
                  and (True, False) not in outcome]
        forbidden = [values for values, outcome in assignments.items() if (True, False) in outcome]
        if not wanted:
            continue

        def matches(guard, values):
            return all(v == -1 or v == b for v, b in zip(guard, values, strict=True))

        options = {}
        for cube in product((-1, 0, 1), repeat=len(_PREDICATES)):
            if any(matches(cube, values) for values in forbidden):
                continue
            cover = sum(1 << i for i, values in enumerate(wanted) if matches(cube, values))
            if cover:
                options[cube] = cover

        def cost(chain):
            return len(chain), sum(v != -1 for cube in chain for v in cube), chain

        @cache
        def best(left):
            if not left:
                return ()
            first = left & -left
            return min(((cube, *best(left & ~cover)) for cube, cover in options.items() if cover & first), key=cost)

        for cube in best((1 << len(wanted)) - 1):
            rows.append({'key': key, 'guard': {name: bool(v) for name, v in zip(_PREDICATES, cube, strict=True)
                                              if v != -1}, 'cut': 1})
    return rows


def _preferred(shape, rows):
    key, values = _features(shape)
    facts = dict(zip(_PREDICATES, values, strict=True))
    return int(any(tuple(row['key']) == key and all(facts[name] == value for name, value in row['guard'].items())
                   for row in rows))


def differential(engine, number):
    random = Random(4075)
    constructor = Constructor(RULES)
    corpus = []
    counts = Counter()
    checked = 0
    for height in (2, 3, 4, 5):
        words = column_words(height)
        structures = tuple(tuple(random.choices(words if i % 4 else range(4 ** height), k=4)) for i in range(number))
        expected = []
        for structure in structures:
            shape = shape_from_columns(structure, height)
            result, seams = zero_truth(shape, constructor)
            if result == 'I1':
                corpus.append((shape, seams))
            counts[result] += 1
            expected.append(result)
        query = ''.join(' '.join(map(str, structure)) + '\n' for structure in structures)
        native = subprocess.run([engine, 'check', str(height)], input=query, text=True,
                                capture_output=True, check=True, timeout=20,
                                creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0)).stdout.splitlines()
        for structure, want, actual in zip(structures, expected, native, strict=True):
            if want != actual:
                raise AssertionError((height, structure, want, actual))
        checked += len(structures)
    train = corpus[::2]
    holdout = corpus[1::2]
    rules = mine_priority(train)
    before = sum(not seams[0] for shape, seams in holdout)
    after = sum(not seams[_preferred(shape, rules)] for shape, seams in holdout)
    return {'cases': checked, 'mismatches': 0, 'classes': dict(counts), 'training': len(train),
            'holdout': len(holdout), 'priority_rules': rules, 'retry_before': before, 'retry_after': after}


def _edges(plan):
    lower = Plan(plan.front, plan.back, plan.cut, plan.sections[:1]).replay()
    for section in plan.sections[1:]:
        pushed = RULES.pin(lower)
        assert pushed is not None
        yield lower, pushed
        lower = section.apply(pushed)


def pattern_transfer(limit):
    """先按整轨留出双针见证，再检查归一规则在已学习轨迹的四个方向。"""
    plans = {}
    for name in ('one_pin_a', 'one_pin_b', 'two_pin'):
        target = RULES.parse(WITNESSES[name])
        plan = solve(target, limit=limit).plan
        if plan is None:
            raise RuntimeError(f'{name} 缺少局部词提取所需的物理证书')
        plans[name] = plan
    one_pin = mine(edge for name, plan in plans.items() if name != 'two_pin' for edge in _edges(plan))
    two_pin_target = RULES.parse(WITNESSES['two_pin'])
    holdout = solve(two_pin_target, limit=limit, hints=one_pin)
    expected = canonical(two_pin_target)[0]
    all_hints = mine(edge for plan in plans.values() for edge in _edges(plan))
    rotations = []
    for turns in range(4):
        target = RULES.rotate(two_pin_target, turns)
        assert canonical(target)[0] == expected
        result = solve(target, limit=limit, hints=all_hints)
        if result.plan:
            assert result.plan.replay() == target and result.plan.pins == 2
        rotations.append({'turns': turns, 'status': result.status, 'attempts_total': result.counts.attempts_total,
                          'attempts_width': result.counts.attempts_width, 'operations': result.counts.by_kind})
    fill = Plan(RULES.parse('P-P-----'), RULES.parse('----P-P-'), 0, (Section(fill='r'),))
    assert fill.replay() == RULES.parse('crcrcrcr')
    return {'i2_fill_replay': fill.replay().to_key(), 'i2_first_hit': False,
            'rows_from_single_pin': sum(map(len, one_pin.values())),
            'two_pin_holdout': {'status': holdout.status, 'attempts': holdout.counts.attempts_total,
                                'operations': holdout.counts.by_kind},
            'rows': sum(map(len, all_hints.values())), 'keys': len(all_hints), 'table': all_hints,
            'trained_two_pin_c4': rotations}


def replay_witnesses(targets, limit):
    rows = []
    for name, target in targets:
        start = perf_counter()
        result = solve(target, limit=limit)
        elapsed = perf_counter() - start
        truth_start = perf_counter()
        reference = Solver4(RULES).solve(target)
        truth_elapsed = perf_counter() - truth_start
        mismatch = result.status != 'pending' and reference.status != result.status
        if mismatch:
            raise AssertionError((name, reference.status, result.status))
        plan = result.plan
        row = {'name': name, 'target': target.to_key(), 'status': result.status, 'truth': reference.status,
               'level': plan.level if plan else None, 'attempts_total': result.counts.attempts_total,
               'attempts_width': result.counts.attempts_width, 'attempts_by_kind': result.counts.by_kind,
               'seconds': elapsed, 'truth_seconds': truth_elapsed}
        if plan:
            assert plan.replay() == target
            row.update(cut=plan.cut, pins=plan.pins, swap_only=[item.to_key() if item else None
                       for item in (plan.front, plan.back)],
                       sections=[{'fill': segment.fill, 'hybrid': [item.to_key() for item in segment.hybrid]}
                                 for segment in plan.sections])
        rows.append(row)
    counts = Counter(row['level'] for row in rows if row['level'] is not None)
    attempts = sorted(row['attempts_total'] for row in rows)
    widths = sorted(row['attempts_width'] for row in rows)
    n = ceil(len(rows) * .99) - 1
    return {'cases': rows, 'classes': dict(counts), 'pending': sum(row['status'] == 'pending' for row in rows),
            'max_attempts': attempts[-1], 'p99_attempts': attempts[n], 'max_width': widths[-1], 'p99_width': widths[n]}


def residual_sample(number):
    """固定种子抽取五层零尾针残余的不同旋转轨道。"""
    random = Random(4504)
    constructor = Constructor(RULES)
    words = column_words(5)
    found = {}
    for _ in range(number * 64):
        structure = tuple(random.choices(words, k=4))
        if max(structure) < 256:
            continue
        raw = shape_from_columns(structure, 5)
        assert raw is not None
        shape, _ = canonical(raw)
        if shape not in found and zero_truth(shape, constructor)[0] == 'residual':
            found[shape] = None
            if len(found) == number:
                return [(f'residual_{i}', shape) for i, shape in enumerate(found, 1)]
    raise RuntimeError(f'零尾针残余抽样只取得 {len(found)} / {number} 个轨道')


def replay_native(target, plan):
    """用 Python 物理核对 Rust 证书中的每次交换、堆叠和顶针。"""
    current = shape_from_columns(tuple(plan['start']), 5)
    assert current is not None
    halves = _halves(current, plan['cut'])
    assert halves is not None
    assert Plan(*halves, plan['cut'], (Section(),)).replay() == current
    for lower, raised in plan['steps']:
        source = shape_from_columns(tuple(lower), 5)
        assert source is not None
        assert _hybrid(current, source).apply(current) == source
        current = RULES.pin(source)
        assert current == shape_from_columns(tuple(raised), 5) and current is not None
    assert _hybrid(current, target).apply(current) == target


def tail_differential(engine, number):
    """对照尾针最短深度，并用 Python 原位 Stack/Pin 重放 Rust 导出的路径。"""
    targets = {shape for _, shape in residual_sample(number)}
    # 达到预期静止格后，其同层邻格还可能在下一轮被支撑。
    linked = shape_from_columns((5, 64, 214, 80), 5)
    assert linked is not None
    targets.add(linked)
    for name, key in WITNESSES.items():
        if name in ('labeled', 'unconfirmed_color'):
            continue
        shape = RULES.parse(key)
        targets.update(RULES.rotate(shape, turn) for turn in range(4))
        if key.count(':') < 4:
            continue
        cells = RULES.cells(shape)
        for z in (0, 3, 4):
            for q in range(4):
                for material in (None, 'Cu', 'cr', PIN):
                    variant = cells.copy()
                    if material is None:
                        variant.pop((z, q), None)
                    else:
                        variant[z, q] = material
                    candidate = RULES.fold(variant)
                    if candidate is not None:
                        targets.add(candidate)
    parts = {EMPTY: 0, 'Cu': 1, PIN: 2, 'cr': 3}
    shapes = sorted(targets, key=lambda shape: shape.to_key())
    query = ''.join(' '.join(str(sum(parts[row[q]] << (2 * z) for z, row in enumerate(shape.layers)))
                            for q in range(4)) + '\n' for shape in shapes)
    results = subprocess.run([engine, 'tail-check', '5'], input=query, text=True, check=True,
                             capture_output=True, timeout=45,
                             creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0)).stdout.splitlines()
    counts = Counter()
    for target, text in zip(shapes, results, strict=True):
        actual = json.loads(text)
        result = solve(target)
        expect = result.plan.level if result.plan else result.status
        if actual['level'] == 'rejected' and expect == 'unsolvable':
            actual['level'] = expect
        if actual['level'] != expect:
            raise AssertionError((target.to_key(), expect, actual))
        if (plan := actual['plan']) is not None:
            replay_native(target, plan)
        counts[expect] += 1
    return {'cases': len(shapes), 'mismatches': 0, 'classes': dict(counts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rust', type=Path, help='零尾针普查可执行文件，启用差分检查')
    parser.add_argument('--samples-per-height', type=int, default=1024)
    parser.add_argument('--names', nargs='+', choices=tuple(WITNESSES), default=list(WITNESSES))
    parser.add_argument('--limit', type=int, help='专用求解器外层候选预算')
    parser.add_argument('--patterns', action='store_true', help='从已知尾针证书提取局部来源词并验证四个方向')
    parser.add_argument('--residual-samples', type=int, default=0, help='与 Solver4 比较的五层零尾针残余样本数')
    parser.add_argument('--tails', type=int, default=0, help='原生尾针差分及物理复演，附加指定数量五层残余')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    targets = ((name, RULES.parse(WITNESSES[name])) for name in args.names)
    data = {'witnesses': replay_witnesses(targets, args.limit)}
    if args.residual_samples > 0:
        data['residual_sample'] = replay_witnesses(residual_sample(args.residual_samples), args.limit)
    if args.rust is not None:
        data['differential'] = differential(str(args.rust.resolve()), args.samples_per_height)
        if args.tails > 0:
            data['tail_differential'] = tail_differential(str(args.rust.resolve()), args.tails)
    if args.patterns:
        data['patterns'] = pattern_transfer(args.limit)
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(args.output)


if __name__ == '__main__':
    main()
