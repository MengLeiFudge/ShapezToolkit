"""Factored native Column A PLA for a normalized four-material column word."""

from argparse import ArgumentParser
from collections import defaultdict
from functools import cache
from itertools import product
import json
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ...mari import shapes
from ...synthesis.corners import CornerBuilder
from ...synthesis.physics import EMPTY, PIN, Shape
from ..circuit import Circuit, Ref, constant, encode_document
from ..compact_audit import audit
from .ported_pin_catalog import _word
from .stream_bus import BusStencil
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed

_MATERIALS = (EMPTY, 'Cu', PIN, 'cr')
_TAGS = ('Cu', 'Cr', 'Cg', 'Cb', 'Cc', 'Cm', 'Cy')


def _classes(words, partners, accepts):
    groups = defaultdict(list)
    for word in words:
        signature = tuple(i for i, partner in enumerate(partners) if accepts(word, partner))
        if signature:
            groups[signature].append(word)
    return tuple(tuple(group) for group in groups.values())


@cache
def _products():
    """Merge local words that have the same admissible completions across the cut."""
    low = tuple(product(_MATERIALS, repeat=3))
    high = tuple(product(_MATERIALS, repeat=2))
    left = _classes(low, high, lambda a, b: CornerBuilder.admissible(a + b))
    right = _classes(high, low, lambda b, a: CornerBuilder.admissible(a + b))
    if len(left) > len(_TAGS) or len(right) > len(_TAGS):
        raise ValueError('列 A 投影类别超过原生标记容量')
    accepted = tuple((i, j) for i, a in enumerate(left) for j, b in enumerate(right)
                     if CornerBuilder.admissible(a[0] + b[0]))
    return left, right, accepted


def _tag(i, q):
    return Shape((tuple(_TAGS[i] if k == q else EMPTY for k in range(4)),))


def _pair_tag(i, j):
    return Shape(((_TAGS[i], EMPTY, _TAGS[j], EMPTY),))


def _split_word(*, stacked=False):
    """Unstack twice without settling the low layers, then join the two top material markers."""
    c = Circuit()
    word = c.add('ConstantSignal', config=constant(None))
    s = BusStencil((7, 5))
    w = s.board
    s.pad('word', word, (0, 4, 0), 2)
    w.wire((0, 4, 0), word, 0)
    lower4 = c.add('VirtualUnstacker', word)
    s.gate(c, lower4.node, (1, 4, 0))
    lower3 = c.add('VirtualUnstacker', lower4)
    s.gate(c, lower3.node, (2, 4, 0))
    top, fourth = Ref(lower4.node, 1), Ref(lower3.node, 1)
    s.trace(top, (1, 3, 0), (1, 1, 0), (5, 1, 0))
    w.wire((1, 3, 0), top, 1)
    w.wire((5, 1, 0), top, 1)
    s.trace(fourth, (2, 3, 0), (2, 2, 0), (4, 2, 0))
    w.wire((2, 3, 0), fourth, 1)
    w.wire((4, 2, 0), fourth, 0)
    upper2 = c.add('VirtualStacker', fourth, top)
    s.gate(c, upper2.node, (5, 2, 0))
    w.wire((6, 2, 0), upper2, 2)
    w.wire((3, 4, 0), lower3, 2)
    if stacked:
        s.trace(upper2, (6, 2, 0), (6, 4, 0))
        s.pad('upper2', upper2, (6, 4, 0), 1)
        s.trace(lower3, (3, 4, 0), (3, 0, 0), (0, 0, 0))
        s.pad('lower3', lower3, (0, 0, 0), 2)
    else:
        s.pad('upper2', upper2, (6, 2, 0), 0)
        s.trace(lower3, (3, 4, 0), (6, 4, 0))
        s.pad('lower3', lower3, (6, 4, 0), 0)
    return s.finish(c, {'word': word}, {'lower3': lower3, 'upper2': upper2})


def _join_tags():
    c = Circuit()
    low, high = (c.add('ConstantSignal', config=constant(None)) for _ in range(2))
    pair = c.add('VirtualStacker', low, high)
    s = BusStencil((3, 3))
    s.pad('low', low, (0, 1, 0), 2)
    s.board.wire((0, 1, 0), low, 0)
    s.pad('high', high, (1, 0, 0), 3)
    s.board.wire((1, 0, 0), high, 1)
    s.gate(c, pair.node, (1, 1, 0))
    s.pad('pair', pair, (2, 1, 0), 0)
    s.board.wire((2, 1, 0), pair, 2)
    return s.finish(c, {'low': low, 'high': high}, {'pair': pair})


def column_tiles(*, shared=False):
    """Three structured arrays with only local 3-layer and 2-layer projections as keys."""
    left, right, accepted = _products()
    lower = lookup_cell(((_word(word), _tag(i, 0)) for i, group in enumerate(left) for word in group),
                        size=(10, 20) if shared else (15, 16),
                        key_pad=(9 if shared else 12, 0), result_pad=(8 if shared else 13, 0))
    upper = lookup_cell(((_word(word), _tag(j, 2)) for j, group in enumerate(right) for word in group),
                        size=(5, 14), key_pad=(2, 0), result_pad=(1, 0))
    if shared:
        products = lookup_cell(((_pair_tag(i, j), 1) for i, j in accepted), size=(15, 10),
                               key_pad=(12, 0), result_pad=(8, 0))
        return (
            (Instance('column_word', _split_word(stacked=True), {'word': 'column_word'}), 12, 1),
            (Instance('column_low', lower, {'key': 'column_word.lower3'}), 1, 1),
            (Instance('column_high', upper, {'key': 'column_word.upper2'}), 14, 6),
            (Instance('column_pair', _join_tags(), {'low': 'column_low.value', 'high': 'column_high.value'}), 16, 22),
            (Instance('column_match', products, {'key': 'column_pair.pair'}), 1, 22),
        )
    products = lookup_cell(((_pair_tag(i, j), 1) for i, j in accepted),
                           size=(10, 12), key_pad=(5, 0, 'W'), result_pad=(8, 0))
    return (
        (Instance('column_word', _split_word(), {'word': 'column_word'}), 1, 1),
        (Instance('column_low', lower, {'key': 'column_word.lower3'}), 1, 8),
        (Instance('column_high', upper, {'key': 'column_word.upper2'}), 17, 8),
        (Instance('column_pair', _join_tags(), {'low': 'column_low.value', 'high': 'column_high.value'}), 18, 24),
        (Instance('column_match', products, {'key': 'column_pair.pair'}), 23, 8),
    )


def verify_column():
    """Check the complete 10-bit space, including the native keys of both projections."""
    left, right, accepted = _products()
    low_classes = {word: i for i, group in enumerate(left) for word in group}
    high_classes = {word: j for j, group in enumerate(right) for word in group}
    native = set(accepted)
    count = 0
    for word in product(_MATERIALS, repeat=5):
        source = shapes.Shape.from_key(_word(word).to_key(), max_layers=5)
        lower4, top = shapes.unstack(source)
        assert lower4 is not None and top is not None
        lower3, fourth = shapes.unstack(lower4)
        assert lower3 is not None and fourth is not None
        upper2 = shapes.stack(fourth, top, max_layers=5)
        if (lower3.to_key() != _word(word[:3]).to_key() or upper2 is None
                or upper2.to_key() != _word(word[3:]).to_key()):
            raise ValueError(f'列 A 原生拆层键改变了层号：{word}')
        i, j = low_classes.get(word[:3]), high_classes.get(word[3:])
        if ((i, j) in native) != CornerBuilder.admissible(word):
            raise ValueError(f'列 A 投影合取与精确判据不一致：{word}')
        count += (i, j) in native
    for i, j in native:
        a = shapes.Shape.from_key(_tag(i, 0).to_key(), max_layers=5)
        b = shapes.Shape.from_key(_tag(j, 2).to_key(), max_layers=5)
        stacked = shapes.stack(a, b, max_layers=5)
        if stacked is None or stacked.to_key() != _pair_tag(i, j).to_key():
            raise ValueError(f'列 A 原生类别键不一致：{i}, {j}')
    return {'words_checked': 4**5, 'admissible_words': count, 'differences': 0,
            'low_classes': len(left), 'high_classes': len(right),
            'low_records': len(low_classes), 'high_records': len(high_classes), 'products': len(native)}


def build():
    return assemble_placed(((tile, 0, x, y) for tile, x, y in column_tiles()), inputs=('column_word',),
                           outputs={'column_a': 'column_match.value'}, foundation='Foundation_2x2', backfill=True)


def export(path):
    start = perf_counter()
    assembly = build()
    encoded = encode_document(assembly.document)
    manifest = assembly.report | {
        'component': 'r3-column-a-preview', 'components': {'column_a': [0]}, 'corridor_boards': [],
        'channels': {'receivers': {}, 'transmitters': {}}, 'global_radio_endpoints': 0, 'timing': None,
        'input_encoding': 'q0 五层 Cu/Ru/Su/Wu 分别表示空、普通块、针、晶体',
        'output_encoding': '通过为 1，拒绝为空',
    }
    sheet = json.dumps(manifest, ensure_ascii=False, indent=2) + '\n'
    compile_seconds = perf_counter() - start
    start = perf_counter()
    proof = assembly.verify(decode(encoded).body, json.loads(sheet))
    equivalent = verify_column()
    verify_seconds = perf_counter() - start
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(encoded + '\n', encoding='utf8')
    path.with_suffix('.json').write_text(sheet, encoding='utf8')
    result = audit(path, scope='r3-combinational')
    result.update(column_truth=equivalent, equivalence=proof, compile_seconds=compile_seconds,
                  verify_seconds=verify_seconds)
    path.with_suffix('.audit.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n', encoding='utf8')
    return result


def main():
    parser = ArgumentParser(description='单独导出列 A 阵列的占格和信号对账试排。')
    parser.add_argument('--output', type=Path, required=True)
    output = parser.parse_args().output
    if output.suffix != '.spz2bp':
        parser.error('列 A 试排须使用 .spz2bp 后缀')
    export(output)


if __name__ == '__main__':
    main()
