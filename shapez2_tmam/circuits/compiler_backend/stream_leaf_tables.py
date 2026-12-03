"""以两块相邻大平台导出两遍验证地址表与叶端释放表。"""

import argparse
import json
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ..circuit import encode_document
from ..compact_audit import _board
from ..factory_assembly.recipe import MAX_STAGES
from .ported_leaf_release import records as release_records
from .ported_recipe_count import successor_records
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed

_ADDRESS_SIZE = (60, 32)
_RELEASE_SIZE = (10, 30)


def build():
    """地址键向东透传，第一页的互斥结果与第二页结果在末端合流。"""
    cut = (MAX_STAGES + 1) // 2
    pads = {'key_pad': (13, 0), 'result_pad': (23, 1)}
    low = lookup_cell(successor_records(0, cut), size=_ADDRESS_SIZE, **pads)
    high = lookup_cell(successor_records(cut, MAX_STAGES), size=_ADDRESS_SIZE, result_tap=(0, 1), **pads)
    release = lookup_cell(release_records(), size=_RELEASE_SIZE, key_pad=(3, 0), result_pad=(6, 0))
    assembly = assemble_placed((
        (Instance('address_low', low, {'key': 'count'}), 0, 1, 1),
        (Instance('address_high', high, {'key': 'count', 'seam': 'address_low.value'}), 1, 1, 1),
        (Instance('release', release, {'key': 'release_key'}), 1, 63, 1),
    ), inputs=('count', 'release_key'), outputs={'increment': 'address_high.value', 'release_lookup': 'release.value'},
        foundation='Foundation_2x4')
    first, second, released = assembly.circuit.aliases
    assembly.circuit.aliases[:] = [first + second, released]
    return assembly


def export(output):
    start = perf_counter()
    assembly = build()
    bp = encode_document(assembly.document)
    report = assembly.report | {
        'component': 'leaf-success-tables-wired',
        'components': {'address_page_low': [0], 'address_page_high_and_release': [1]},
        'corridor_boards': [], 'channels': {'receivers': {}, 'transmitters': {}}, 'global_radio_endpoints': 0,
        'address_range': (0, MAX_STAGES), 'release_records': sum(1 for _ in release_records()),
    }
    report_text = json.dumps(report, ensure_ascii=False, indent=2) + '\n'
    export_start = perf_counter()
    body = decode(bp).body
    proof = assembly.verify(body, json.loads(report_text))
    verify_seconds = perf_counter() - export_start
    if proof['seam_pairs'] != 2 or proof['unloaded_wire_entries']:
        raise ValueError('查表大板须经两对板缝互联，且所有导线均有驱动和消费者')
    boards = [_board(i, board, board['B']['Entries']) for i, board in enumerate(body['Entries'])]
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(bp + '\n', encoding='utf-8')
    output.with_suffix('.json').write_text(report_text, encoding='utf-8')
    result = {'address_records': MAX_STAGES, 'release_records': report['release_records'],
              'wire_cell_share': sum(board['wire_cells'] for board in boards) / sum(board['cells'] for board in boards),
              'outline': '8x2', 'build_and_export_seconds': perf_counter() - start - verify_seconds,
              'verify_seconds': verify_seconds, 'equivalence': proof,
              'boards': [{key: board[key] for key in ('size', 'buildings', 'cells', 'capacity', 'wire_cells', 'density',
                                                     'layers', 'radios', 'errors', 'unknown')} for board in boards]}
    output.with_suffix('.audit.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('蓝图输出路径须使用 .spz2bp 后缀')
    print(json.dumps(export(args.output), ensure_ascii=False, indent=2))


if __name__ == '__main__':
    main()
