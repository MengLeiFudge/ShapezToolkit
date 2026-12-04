"""合并四象限五层尾针普查分片，并压缩已复演证书使用的列来源关系。"""

import argparse
import json
import subprocess
from collections import Counter, defaultdict
from itertools import chain
from pathlib import Path

from .inverse import pin_column
from .physics import EMPTY, PIN
from .specialized4 import column_words, shape_from_columns
from .specialized4_audit import replay_native
from .specialized4_cover import recognize_double

_PARTS = (EMPTY, 'Cu', PIN, 'cr')
_CLASSES = ('unsolvable', 'I3', 'I4')


def _fields(word):
    return tuple((word >> (2 * z)) & 3 for z in range(5))


def _key(word, mode):
    if mode == 'word':
        return (word,)
    base, *upper = _fields(word)
    pinned = base == 2
    retained = int(base == 1) + sum(cell in (1, 2) for cell in upper)
    if mode == 'source_count':
        return int(pinned), retained
    if mode == 'forced_count':
        return int(pinned), retained, upper.count(3)
    return ()


def _payload(pushed, source):
    _, *upper = _fields(pushed)
    low = _fields(source)[:4]
    keep = sum(1 << r for r, cell in enumerate(low) if cell in (1, 2))
    auxiliary = sum(1 << r for r, cell in enumerate(low) if cell == 3 and upper[r] != 3)
    target = tuple(_PARTS[c] for c in _fields(pushed))
    if pin_column(target, keep, auxiliary) != tuple(_PARTS[c] for c in low):
        raise AssertionError((pushed, source, keep, auxiliary))
    return keep, auxiliary


def _grammar(witnesses, mode):
    """固定见证和键文法时，每种实际使用的键、载荷组合至少需要一行。"""
    rows = defaultdict(set)
    for pushed, source in witnesses:
        rows[_key(pushed, mode)].add(_payload(pushed, source))
    peak_raw = peak_live = 0
    for word in column_words(5):
        options = rows.get(_key(word, mode), ())
        target = tuple(_PARTS[c] for c in _fields(word))
        live = sum(pin_column(target, keep, extra) is not None for keep, extra in options)
        peak_raw = max(peak_raw, len(options))
        peak_live = max(peak_live, live)
    return {'rows': sum(map(len, rows.values())), 'keys': len(rows), 'peak_raw_column': peak_raw,
            'peak_decoded_column': peak_live,
            'table': [[key, sorted(options)] for key, options in sorted(rows.items())]}


def _profiles(witnesses):
    return {name: _grammar(witnesses, name) for name in ('shared', 'source_count', 'forced_count', 'word')}


def _summary(hist):
    count = hist.total()
    if not count:
        return {'cases': 0, 'max': None, 'p99': None, 'histogram': []}
    rows = sorted(hist.items())
    at = (99 * count + 99) // 100
    for key, amount in rows:
        at -= amount
        if at <= 0:
            return {'cases': count, 'max': rows[-1][0], 'p99': key, 'histogram': rows}
    raise AssertionError('候选直方图缺少计数')


def _read_shard(path):
    text = path.read_text(encoding='utf-8')
    data = {entry['line']: entry for entry in (json.loads(line) for line in text.splitlines() if line.startswith('{'))}
    total, tails = data['total'], data['tails']
    total['restricted'] = data['mode'].get('restricted', False)
    if total['height'] != 5 or total['column_count'] != 476 or total['bad_prefix'] or not data['mode']['eligible_only']:
        raise ValueError(f'分片口径错误 {path}')
    if sum(tails['counts']) != total['residual']:
        raise ValueError(f'残余数与分类合计不同 {path}')
    return total, tails


def combine(zero, paths):
    """核对秩区间完整后才报告全局数，必要条件排除了未进入尾针扫描的其余残余。"""
    shards = sorted(map(_read_shard, paths), key=lambda pair: pair[0]['start'])
    stop = 0
    eligible = Counter()
    stats = {'attempts': [Counter() for _ in _CLASSES], 'widths': [Counter() for _ in _CLASSES]}
    families = Counter()
    samples = []
    double_proofs = {}
    work = Counter()
    for total, tails in shards:
        if total['start'] != stop or total['end'] <= stop:
            raise ValueError(f'分片遗漏或重叠，期待下一个秩从 {stop} 开始')
        stop = total['end']
        eligible.update(dict(zip(_CLASSES, tails['counts'], strict=True)))
        work.update({key: tails[key] for key in ('images', 'prefixes', 'closures')})
        for field, histograms in stats.items():
            for histogram, incoming, count in zip(histograms, tails[field], tails['counts'], strict=True):
                if sum(n for _, n in incoming) != count:
                    raise ValueError(f'{field} 直方图缺少计数')
                histogram.update(dict(incoming))
        families.update({(kind, step, pushed, source): n for kind, step, pushed, source, n in tails['local_witnesses']})
        samples.extend(tails['examples'])
        for row in tails.get('double_proofs', ()):
            target = tuple(row['target'])
            shape = shape_from_columns(target, 5)
            assert shape is not None and len(row['plan']['steps']) == 2
            if target in double_proofs or target != min(target[i:] + target[:i] for i in range(4)):
                raise ValueError(f'重复或未归一的双针轨道 {target}')
            replay_native(shape, row['plan'])
            double_proofs[target] = row
    if double_proofs and len(double_proofs) != eligible['I4']:
        raise ValueError('双针复演证书缺失')
    if len({row['restricted'] for row, _ in shards}) != 1:
        raise ValueError('不可混合原普查与受表约束的分片')
    if stop != 476:
        raise ValueError(f'分片只覆盖至秩 {stop}')
    if families.total() != 4 * (eligible['I3'] + 2 * eligible['I4']):
        raise ValueError('证书数量和局部来源边计数不一致')
    if sum(eligible.values()) > zero['residual']:
        raise ValueError('进入尾针的轨道数超出零尾针残余')
    skipped = zero['residual'] - sum(eligible.values())
    unsolvable = skipped + eligible['unsolvable'] + zero['rejected_k']
    counts = {'I0': zero['i0'], 'I1': zero['i1'], 'I2': 0, 'I3': eligible['I3'], 'I4': eligible['I4'],
              'unsolvable': unsolvable}
    if sum(counts.values()) != zero['orbits']:
        raise ValueError('全局分类数与旋转商不一致')
    profiles = {}
    for name, kind in (('I3', 1), ('I4', 2), ('shared', 0)):
        pairs = {(pushed, source) for k, _, pushed, source in families if k == kind or kind == 0}
        profiles[name] = _profiles(pairs)
    per_class = {field: {name: _summary(hist) for name, hist in zip(_CLASSES, histograms, strict=True)}
                 for field, histograms in stats.items()}
    global_work = {}
    for field, histograms in stats.items():
        all_cases = Counter({0: zero['orbits'] - eligible.total()})
        for histogram in histograms:
            all_cases.update(histogram)
        global_work[field] = _summary(all_cases)
    worst = [max((t['worst_attempts'][i] for _, t in shards), key=lambda row: row[0]) for i in range(3)]
    return {'counts': counts, 'orbits': zero['orbits'], 'eligible_residual': dict(eligible),
            'necessary_rejection_inside_residual': skipped, 'zero_table_stages': ['I0', 'I1', 'I2'],
            'attempt_scope': 'tail search only, before memoization', 'global': global_work,
            'per_tail_class': per_class, 'worst': dict(zip(_CLASSES, worst, strict=True)),
            'work': dict(work), 'proof_examples': samples, 'shards': [row for row, _ in shards],
            'double_proofs_python_replayed': len(double_proofs), 'double_proofs': list(double_proofs.values()),
            'tables': profiles,
            'table_scope': 'minimal in each fixed key grammar for the selected witnesses'}


def _filter_text(profile, mode):
    indexed = {tuple(key): values for key, values in profile['table']}
    for word in range(1024):
        options = indexed.get(_key(word, mode), ())
        target = tuple(_PARTS[c] for c in _fields(word))
        for keep, extra in options:
            if (low := pin_column(target, keep, extra)) is not None:
                yield f'{word} {sum(_PARTS.index(part) << (2 * z) for z, part in enumerate(low))}\n'


def benchmark_double(engine, source_table, targets):
    """已证明属于 I4 的目标直接进入双针分支，按全域统计其尝试。"""
    data = ''.join(' '.join(map(str, target)) + '\n' for target in targets)
    actual = subprocess.run([engine, 'double-check', '5', source_table], text=True, input=data,
                            capture_output=True, check=True, timeout=90,
                            creationflags=getattr(subprocess, 'CREATE_NO_WINDOW', 0)).stdout.splitlines()
    attempts, widths = Counter(), Counter()
    for target, row in zip(targets, actual, strict=True):
        result = json.loads(row)
        shape = shape_from_columns(tuple(target), 5)
        assert shape is not None and result['level'] == 'I4'
        replay_native(shape, result['plan'])
        attempts[result['attempts']] += 1
        widths[result['width']] += 1
    return {'attempts': _summary(attempts), 'widths': _summary(widths)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--zero', type=Path, required=True, help='上一轮 report.json')
    parser.add_argument('--shards', type=Path, action='append', nargs='+', required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--filter-output', type=Path, help='导出给 Rust 普查使用的允许列来源对')
    parser.add_argument('--filter-mode', choices=('shared', 'source_count', 'forced_count', 'word'), default='word')
    parser.add_argument('--reference', type=Path, help='核对限制列来源表后与原普查计数一致')
    parser.add_argument('--double-engine', type=Path, help='复演全部 I4 并实测专用 26 词分支')
    args = parser.parse_args()
    original = json.loads(args.zero.read_text(encoding='utf-8'))
    result = combine(original['scope']['admissible_census'], chain.from_iterable(args.shards))
    args.output.parent.mkdir(parents=True, exist_ok=True)
    if result['double_proofs']:
        targets = [tuple(proof['target']) for proof in result['double_proofs']]
        result['double_recognizer'] = recognize_double(targets)
        if args.double_engine:
            profiles = result['tables']['I4']
            result['double_specialized'] = {}
            for mode in ('shared', 'word'):
                filename = args.output.with_suffix(f'.i4-{mode}-sources.txt')
                filename.write_text(''.join(_filter_text(profiles[mode], mode)), encoding='utf-8')
                result['double_specialized'][mode] = benchmark_double(args.double_engine, filename, targets)
    if args.reference is not None:
        reference = json.loads(args.reference.read_text(encoding='utf-8'))
        if result['counts'] != reference['counts']:
            raise ValueError('局部来源表与原普查分类数不同')
        result['same_counts_as_reference'] = True
    if args.filter_output is not None:
        profile = result['tables']['shared'][args.filter_mode]
        args.filter_output.write_text(''.join(_filter_text(profile, args.filter_mode)), encoding='utf-8')
    args.output.write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
