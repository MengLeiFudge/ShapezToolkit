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
from .spec_r3_column import column_tiles, verify_column
from .spec_r3_half import half_channel_cell, half_result_cell
from .spec_r3_hybrid import PORTS as HYBRID_PORTS, verify_hybrid_corner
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


def source_records(*, column_payload=False):
    """按 `Tables::restrict` 保留低四层字的升序，供游标逐项读取。

    column_payload 直接返回四层材料标记列。空角也有标记，与未命中的空信号区分。
    """
    for page, rows in enumerate((SOURCE_ROWS, DOUBLE_SOURCE_ROWS)):
        for word, group in groupby(rows, key=itemgetter(0)):
            column = tuple(_MATERIALS[(word >> (2 * z)) & 3] for z in range(5))
            candidates = []
            for _, keep, extra in group:
                low = pin_column(column, keep, extra)
                if low is None:
                    raise ValueError(f'来源表包含不合法的列掩码 {word, keep, extra}')
                code = sum(_MATERIALS.index(part) << (2 * z) for z, part in enumerate(low))
                candidates.append((code, keep, extra, low))
            if len({row[0] for row in candidates}) != len(candidates) or len(candidates) > len(_RANK_COLORS):
                raise ValueError(f'来源列 {word} 的低四层词重复或超出游标容量')
            shape = _word(column)
            for rank, (_, keep, extra, low) in enumerate(sorted(candidates)):
                # 材料标记都是普通块。虚拟染色只给最上一层标记带上游标色。
                top = (shape.layers[-1][0][0] + _RANK_COLORS[rank], EMPTY, EMPTY, EMPTY)
                tagged = Shape((*shape.layers[:-1], top))
                payload = _word(low) if column_payload else 1 + ((extra << _KEEP_BITS) | keep)
                yield _RULES.rotate(tagged, 2 * page), payload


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


def source_layout(*, with_guard=False, with_channel=False, with_hybrid=False, with_column=False, east_height=False,
                  separate_hybrid=False, separate_half=False, column_payload=False):
    with_hybrid = (with_hybrid or with_column) and not separate_hybrid
    with_channel |= with_hybrid or with_column
    key = _key_cell()
    rows = tuple(source_records(column_payload=column_payload))
    split = lookup_capacity(_MAIN_SIZE)
    main = lookup_cell(rows[:split], size=_MAIN_SIZE, key_pad=(23, 0), result_pad=(12, 0), result_tap=(23, 1))
    last = lookup_cell(rows[split:], size=_LAST_SIZE, key_pad=(2, 0), result_pad=(2, 1))
    positions = ((Instance('address', key, {name: name for name in key.inputs}), 0, 27, 1),
                 (Instance('main', main, {'key': 'address.key', 'seam': 'last.value'}), 0, 1, 1),
                 (Instance('last', last, {'key': 'address.key'}), 0, 27, 15))
    inputs = tuple(key.inputs)
    outputs = {'payload': 'main.value'}
    foundation = _FOUNDATION
    if with_guard or with_channel:
        pairs = pair_cell(north_inputs=with_channel, with_hybrid=with_hybrid)
        pair_x, pair_y = (34, 2) if with_channel else (46, 1)
        guard_x, guard_y = 33, pair_y + pairs.size[1] + 1
        pla = guard_cell(key_x=pair_x + pairs.pads['left'][0] - guard_x)
        positions = ((Instance('pairs', pairs, {name: name for name in pairs.inputs}), 0, pair_x, pair_y),
                     (Instance('guard', pla, {'left': 'pairs.left', 'right': 'pairs.right'}), 0, guard_x, guard_y),
                     *positions)
        inputs += tuple(pairs.inputs)
        outputs['i4_allowed'] = 'guard.allowed'
        if with_hybrid:
            outputs['hybrid_corner'] = 'pairs.hybrid_corner'
        foundation = 'Foundation_2x3'
    if with_channel:
        channel = half_channel_cell(check_half=not with_column, east_height=east_height)
        positions += ((Instance('channel', channel, {name: name for name in channel.inputs}), 0, 43, 1),)
        inputs += tuple(channel.inputs)
        outputs.update({name: f'channel.{name}' for name in channel.outputs})
    if with_column:
        positions = tuple((tile, page, x + 20, y) for tile, page, x, y in positions)
        positions = (*((tile, 0, x, y) for tile, x, y in column_tiles(shared=True)), *positions)
        inputs += ('column_word',)
        outputs['column_a'] = 'column_match.value'
        if not separate_half:
            result = Instance('half_result', half_result_cell(), {
                'half': 'half', 'column_a': 'column_match.value', 'other_column_a': 'other_column_a',
            })
            positions = ((result, 0, 16, 25), *positions)
            inputs += ('half', 'other_column_a')
            outputs['half_a'] = 'half_result.half_a'
        foundation = 'Foundation_2x4'
    return positions, inputs, outputs, foundation


def merge_source_payload(assembly, positions):
    """两段来源 ROM 的键互斥，合并同一条物理载荷线的驱动组。"""
    start = 0
    payload = {}
    for instance, _, _, _ in positions:
        groups = instance.cell.circuit.aliases
        if instance.name in ('main', 'last'):
            if len(groups) != 1:
                raise ValueError(f'来源 ROM {instance.name} 须恰有一组载荷驱动')
            payload[instance.name] = start
        start += len(groups)
    aliases = assembly.circuit.aliases
    main, last = payload['main'], payload['last']
    aliases[main] += aliases[last]
    del aliases[last]


def build(*, with_guard=False, with_channel=False, with_hybrid=False, with_column=False) -> Assembly:
    with_hybrid |= with_column
    with_channel |= with_hybrid
    positions, inputs, outputs, foundation = source_layout(
        with_guard=with_guard, with_channel=with_channel, with_hybrid=with_hybrid, with_column=with_column)
    levels = dict.fromkeys((*HYBRID_PORTS, 'hybrid_corner'), 1) if with_hybrid else None
    assembly = assemble_placed(positions, inputs=inputs, outputs=outputs, foundation=foundation,
                               backfill=with_channel, public_levels=levels,
                               defer=(*HYBRID_PORTS, 'pairs.hybrid_corner') if with_hybrid else ())
    merge_source_payload(assembly, positions)
    return assembly


def _verify_shorts(body, manifest):
    rows = [_board(index, board, board['B']['Entries']) for index, board in enumerate(body['Entries'])]
    errors = []
    public = _declared_ports(rows, manifest, errors)
    counts, _ = _short_links(rows, public)
    if errors or any(counts[k] for k in ('unpaired', 'ambiguous', 'fanout', 'public_paired')):
        raise ValueError(f'来源表的板内短距配对或公开凹口异常 {dict(counts)} {errors}')
    return {'local_pairs': counts['local'], 'open_ports': len(public)}


def export(output: Path, *, with_guard=False, with_channel=False, with_hybrid=False, with_column=False) -> dict:
    start = perf_counter()
    with_hybrid |= with_column
    with_channel |= with_hybrid
    with_guard |= with_channel
    assembly = build(with_guard=with_guard, with_channel=with_channel, with_hybrid=with_hybrid, with_column=with_column)
    encoded = encode_document(assembly.document)
    component = ('source-column' if with_column else 'source-hybrid' if with_hybrid else 'source-channel' if with_channel else
                 'source-guard' if with_guard else 'source-rom')
    manifest = assembly.report | {
        'component': f'tmam-4q5l-r3-{component}',
        'components': {component.replace('-', '_'): [0]},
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
    if with_channel:
        manifest['half_channel'] = {
            'remaining': '原色形状；top 为最高原层移至底层，remainder 保留其余层号',
            'height_seed': '计高用填晶副本，保持原高度；控制器可用同一拆层口逐层计数',
            'row': '原色单行；rotated 顺时针转一列，material/color 读取未旋转行的 q0',
            **({} if with_column else {'half': '位于 q0/q1 的标准半形；stable 为原生半切前后相等'}),
        }
    if with_hybrid:
        manifest['hybrid_corner'] = {
            'inputs': ['hybrid_target', 'hybrid_prefix'],
            'precondition': '原层单行；前缀是原色子集并保留全部晶体',
            'output': '仅在该象限未保留时输出目标 q0 原色单角；空角输出空信号',
        }
    if with_column:
        manifest['column_a'] = {'input': 'column_word，q0 五层 Cu/Ru/Su/Wu 材料字', 'output': '通过为 1，拒绝为空'}
        manifest['half_a'] = {'half': 'q0/q1 的标准半形', 'other_column_a': '调度器送入同一半形另一列的已采样判定',
                              'output': '两列 A 均为真且半切稳定时为 1，否则为 0'}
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
    if with_hybrid:
        result['hybrid_equivalence'] = verify_hybrid_corner()
    if with_column:
        result['column_equivalence'] = verify_column()
    output.with_suffix('.audit.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n',
                                                 encoding='utf8')
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--with-guard', action='store_true', help='同板附加 I4 入口守卫')
    parser.add_argument('--with-channel', action='store_true', help='同板附加 I4 守卫与 HalfFive 读层通道')
    parser.add_argument('--with-hybrid', action='store_true', help='同板附加 HalfFive 通道与 Hybrid 单角切片')
    parser.add_argument('--with-column', action='store_true', help='同板附加列 A 投影判据')
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('来源表输出须使用 .spz2bp 后缀')
    export(args.output, with_guard=args.with_guard, with_channel=args.with_channel, with_hybrid=args.with_hybrid,
           with_column=args.with_column)


if __name__ == '__main__':
    main()
