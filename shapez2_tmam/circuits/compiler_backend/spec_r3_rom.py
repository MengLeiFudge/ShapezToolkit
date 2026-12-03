"""导出四象限五层 R3 精确来源表，供单通道尾针枚举器读取。"""

import argparse
import json
from itertools import groupby
from operator import itemgetter
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ...synthesis.inverse import pin_column
from ...synthesis.physics import EMPTY, PIN, Rules, Shape
from ..circuit import Circuit, constant, encode_document
from ..compact_audit import _board, _declared_ports, _short_links, audit
from .ported_closure_logic import _choose
from .ported_pin_catalog import _word
from .spec_r3_pla import guard_cell, pair_cell, verify_guard
from .spec_r3_sources import DOUBLE_SOURCE_ROWS, SOURCE_ROWS
from .stream_dense_cells import lookup_capacity, lookup_cell
from .stream_pack import Assembly, Cell, Instance, assemble_placed, compile_cell

_MATERIALS = (EMPTY, 'Cu', PIN, 'cr')
_RULES = Rules(4, 5)
_RANK_COLORS = 'rgbcmy'
_KEEP_BITS = 4
_MAIN_SIZE = (25, 32)
_LAST_SIZE = (5, 18)
_KEY_SIZE = (6, 12)
_FOUNDATION = 'Foundation_2x2'


def source_records():
    """按 `Tables::restrict` 保留低四层字的升序，供游标逐项读取。"""
    for page, rows in enumerate((SOURCE_ROWS, DOUBLE_SOURCE_ROWS)):
        for word, group in groupby(rows, key=itemgetter(0)):
            column = tuple(_MATERIALS[(word >> (2 * z)) & 3] for z in range(5))
            candidates = []
            for _, keep, extra in group:
                low = pin_column(column, keep, extra)
                if low is None:
                    raise ValueError(f'来源表包含不合法的列掩码 {word, keep, extra}')
                code = sum(_MATERIALS.index(part) << (2 * z) for z, part in enumerate(low))
                candidates.append((code, keep, extra))
            if len({code for code, _, _ in candidates}) != len(candidates) or len(candidates) > len(_RANK_COLORS):
                raise ValueError(f'来源列 {word} 的低四层词重复或超出游标容量')
            shape = _word(column)
            for rank, (_, keep, extra) in enumerate(sorted(candidates)):
                # 材料标记都是普通块。虚拟染色只给最上一层标记带上游标色。
                top = (shape.layers[-1][0][0] + _RANK_COLORS[rank], EMPTY, EMPTY, EMPTY)
                tagged = Shape((*shape.layers[:-1], top))
                yield _RULES.rotate(tagged, 2 * page), 1 + ((extra << _KEEP_BITS) | keep)


def _key_cell() -> Cell:
    circuit = Circuit()
    ports = {name: circuit.add('ConstantSignal', config=constant(None))
             for name in ('word', 'rank_color', 'double')}
    word = ports['word']
    opposite = circuit.add('VirtualRotator', circuit.add('VirtualRotator', word))
    rotated = _choose(circuit, ports['double'], opposite, word)
    key = circuit.add('VirtualPainter', rotated, ports['rank_color'])
    facing = {'word': (2, 0), 'rank_color': (7, 1), 'double': (11, 2), 'key': (5, 2)}
    return compile_cell(circuit, ports, {'key': key}, size=_KEY_SIZE, facing=facing)


def build(*, with_guard=False) -> Assembly:
    key = _key_cell()
    rows = tuple(source_records())
    split = lookup_capacity(_MAIN_SIZE)
    main = lookup_cell(rows[:split], size=_MAIN_SIZE, key_pad=(23, 0), result_pad=(12, 0), result_tap=(23, 1))
    last = lookup_cell(rows[split:], size=_LAST_SIZE, key_pad=(2, 0), result_pad=(2, 1))
    positions = ((Instance('address', key, {name: name for name in key.inputs}), 0, 27, 1),
                 (Instance('main', main, {'key': 'address.key', 'seam': 'last.value'}), 0, 1, 1),
                 (Instance('last', last, {'key': 'address.key'}), 0, 27, 15))
    inputs = tuple(key.inputs)
    outputs = {'payload': 'main.value'}
    foundation = _FOUNDATION
    if with_guard:
        pairs = pair_cell()
        positions = ((Instance('pairs', pairs, {name: name for name in pairs.inputs}), 0, 46, 1),
                     (Instance('guard', guard_cell(), {'left': 'pairs.left', 'right': 'pairs.right'}), 0, 33, 8),
                     *positions)
        inputs += tuple(pairs.inputs)
        outputs['i4_allowed'] = 'guard.allowed'
        foundation = 'Foundation_2x3'
    assembly = assemble_placed(positions, inputs=inputs, outputs=outputs, foundation=foundation)
    # 两段查询表的键互斥，各自结果支路并到同一条载荷线上。
    aliases = assembly.circuit.aliases
    aliases[-2:] = [aliases[-2] + aliases[-1]]
    return assembly


def _verify_shorts(body, manifest):
    rows = [_board(index, board, board['B']['Entries']) for index, board in enumerate(body['Entries'])]
    errors = []
    public = _declared_ports(rows, manifest, errors)
    counts, _ = _short_links(rows, public)
    if errors or any(counts[k] for k in ('unpaired', 'ambiguous', 'fanout', 'public_paired')):
        raise ValueError(f'来源表的板内短距配对或公开凹口异常 {dict(counts)} {errors}')
    return {'local_pairs': counts['local'], 'open_ports': len(public)}


def export(output: Path, *, with_guard=False) -> dict:
    start = perf_counter()
    assembly = build(with_guard=with_guard)
    encoded = encode_document(assembly.document)
    manifest = assembly.report | {
        'component': 'tmam-4q5l-r3-source-guard' if with_guard else 'tmam-4q5l-r3-source-rom',
        'components': {'source_guard' if with_guard else 'source_rom': [0]},
        'corridor_boards': [],
        'channels': {'receivers': {}, 'transmitters': {}},
        'global_radio_endpoints': 0,
        'timing': None,
        'source_rows': {'one_pin': len(SOURCE_ROWS), 'two_pin': len(DOUBLE_SOURCE_ROWS)},
        'address_encoding': {'word': '五层 q0 原生材料标记字，从底到顶以 Cu/Ru/Su/Wu 记空/普通/针/晶',
                             'rank_color': list(_RANK_COLORS), 'double': '0=一针表，1=二针表'},
        'payload_encoding': {'present': '1 + keep + (extra << 4)', 'missing': None},
    }
    if with_guard:
        manifest['i4_guard'] = {'inputs': [f'word{q}' for q in range(4)], 'output': 'i4_allowed',
                                'encoding': 'D4 归一化的四列，分别以 q0 五层 Cu/Ru/Su/Wu 表示空/普通/针/晶'}
    report_text = json.dumps(manifest, ensure_ascii=False, indent=2) + '\n'
    compiled = perf_counter()
    body = decode(encoded).body
    decoded_manifest = json.loads(report_text)
    proof = assembly.verify(body, decoded_manifest)
    component_shorts = _verify_shorts(body, decoded_manifest)
    verify_seconds = perf_counter() - compiled
    if proof['unloaded_wire_entries']:
        raise ValueError('来源表含未接通的导线')

    write_start = perf_counter()
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(encoded + '\n', encoding='utf8')
    interface = output.with_suffix('.json')
    interface.write_text(report_text, encoding='utf8')
    export_seconds = compiled - start + perf_counter() - write_start

    start = perf_counter()
    result = audit(output, interface, scope='r3-combinational')
    result.update(build_and_export_seconds=export_seconds, verify_seconds=verify_seconds,
                  audit_seconds=perf_counter() - start, equivalence=proof, component_short_links=component_shorts)
    if with_guard:
        result['guard_equivalence'] = verify_guard()
    output.with_suffix('.audit.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n',
                                                 encoding='utf8')
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--with-guard', action='store_true', help='同板附加 I4 入口守卫')
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('来源表输出须使用 .spz2bp 后缀')
    export(args.output, with_guard=args.with_guard)


if __name__ == '__main__':
    main()
