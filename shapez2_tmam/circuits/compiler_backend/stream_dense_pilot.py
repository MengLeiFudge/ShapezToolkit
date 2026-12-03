"""Export a large-board pilot from the Pin catalog and the workcell address table."""

import argparse
import json
from collections import Counter
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ...mari.blueprint import _kind
from ..circuit import Circuit, encode_document
from ..compact_audit import _board
from ..factory_assembly.recipe import MAX_STAGES
from .ported_direct_root import _inputs
from .ported_pin_catalog import _records, tag_word
from .ported_recipe_count import successor_records
from .stream_dense_cells import cell_metrics, lookup_capacity, lookup_cell
from .stream_pack import Instance, assemble, compile_cell


_SIZE = (20, 52)


def _catalog_cells():
    circuit = Circuit()
    ports = _inputs(circuit, ('word', 'rank'))
    tagged = tag_word(circuit, ports['word'], ports['rank'])
    page = compile_cell(circuit, ports, {'tagged': tagged}, size=(9, 13),
                        facing={'word': (4, 0), 'rank': (7, 1), 'tagged': (5, 2)})
    catalog = lookup_cell(_records(), size=_SIZE, key_pad=(5, 2, 'W'), result_pad=(14, 2))
    end = min(MAX_STAGES, lookup_capacity(_SIZE))
    address = lookup_cell(successor_records(0, end), size=_SIZE, key_pad=(13, 0), result_pad=(13, 0))
    return page, catalog, address, end


def build(output):
    start = perf_counter()
    page, catalog, address, end = _catalog_cells()
    template_seconds = perf_counter() - start
    rows = [(Instance('page', page, {'word': 'word', 'rank': 'rank'}),
             Instance('catalog', catalog, {'key': 'page.tagged'}),
             Instance('address', address, {'key': 'address'}))]
    assembly = assemble(rows, inputs=('word', 'rank', 'address'),
                        outputs={'page': 'catalog.value', 'next_address': 'address.value'})
    build_seconds = perf_counter() - start
    manifest = json.dumps(assembly.report, ensure_ascii=False, indent=2)
    encoded = encode_document(assembly.document)
    export_seconds = perf_counter() - start
    verify_start = perf_counter()
    blueprint = decode(encoded).body
    proof = assembly.verify(blueprint, json.loads(manifest))
    verify_seconds = perf_counter() - verify_start
    board, = blueprint['Entries']
    entries = board['B']['Entries']
    measured = _board(0, board, entries)
    gates = Counter(_kind(entry) for entry in entries)
    by_layer = {}
    for layer in range(3):
        counts = Counter(_kind(entry) for entry in entries if entry.get('L', 0) == layer)
        by_layer[layer] = {'logic': sum(n for name, n in counts.items() if name.startswith('LogicGate')),
                           'virtual': sum(n for name, n in counts.items() if name.startswith('Virtual')),
                           'constants': counts['ConstantSignal']}
    wire_share = measured['wire_cells'] / measured['cells']
    devices = sum(sum(layer.values()) for layer in by_layer.values())
    logic_and_constants = sum(layer['logic'] + layer['constants'] for layer in by_layer.values())
    templates = {name: cell_metrics(cell) for name, cell in (('page_selector', page), ('pin_catalog', catalog),
                                                              ('address_page', address))}
    metrics = {'foundation': '3x3', 'islands': measured['islands'], 'island_layers': [board.get('Z', 0)],
               'entries': measured['buildings'], 'effective_entries': measured['buildings'] - proof['unloaded_wire_entries'],
               'capacity': measured['capacity'], 'occupied_cells': measured['cells'], 'density': measured['density'],
               'layers': [measured['layers'].get(z, 0) * 3 / measured['capacity'] for z in range(3)],
               'devices_by_layer': by_layer, 'devices': devices, 'logic_and_constants': logic_and_constants,
               'cells_per_device': measured['cells'] / devices,
               'wire_share': wire_share, 'global_radios': measured['radios'], 'geometry_errors': measured['errors'],
               'duplicate_cells': measured['duplicated'], 'unknown_footprints': measured['unknown'], 'kinds': dict(gates)}
    result = {'templates': templates, 'pin_records': len(catalog.nodes) // 4,
              'address_range': [0, end], 'full_address_range': [0, MAX_STAGES], 'board': metrics,
              'template_seconds': template_seconds, 'build_seconds': build_seconds,
              'build_and_encode_seconds': export_seconds, 'verify_export_seconds': verify_seconds,
              'equivalence': proof}
    result['phase_1b_board_pass'] = (board.get('Z', 0) == 0 and not measured['radios'] and measured['density'] >= .60
                                     and metrics['effective_entries'] >= 3500 and logic_and_constants >= 400 and wire_share <= .78
                                     and not proof['unloaded_wire_entries'] and export_seconds < 5 and verify_seconds < 5
                                     and all(templates[name]['density'] >= .60 and templates[name]['wire_share'] <= .78
                                             for name in ('pin_catalog', 'address_page')))
    output.parent.mkdir(parents=True, exist_ok=True)
    if result['phase_1b_board_pass']:
        write_start = perf_counter()
        output.write_text(encoded + '\n', encoding='utf-8')
        output.with_suffix('.json').write_text(manifest + '\n', encoding='utf-8')
        result['build_and_export_seconds'] = export_seconds + perf_counter() - write_start
        result['phase_1b_board_pass'] = result['build_and_export_seconds'] < 5
    output.with_suffix('.audit.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('蓝图输出路径须使用 .spz2bp 后缀')
    result = build(args.output)
    print(json.dumps(result, ensure_ascii=False, indent=2))
    return 0 if result['phase_1b_board_pass'] else 1


if __name__ == '__main__':
    raise SystemExit(main())
