"""导出共享 K/G 支撑扫描的两种重复元件和大平台原生接线证明。"""

import argparse
import json
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ...mari.blueprint import _kind
from ..circuit import Circuit
from ..compact_audit import _board, _footprint
from . import _write_blueprint
from .ported_direct_root import _inputs
from .ported_kg_support import _REACHED, _SEEDS, _marks, _spread
from .stream_pack import Instance, assemble, compile_cell

_LINK = dict(zip(_REACHED, ((3, 0), (5, 1), (7, 2), (9, 0)), strict=True))
_SEAM = dict(zip(_SEEDS, ((4, 1), (5, 2), (6, 1), (4, 2), (4, 0), (7, 0), (6, 0), (7, 2)), strict=True))


def _templates():
    circuit = Circuit()
    pins = _inputs(circuit, _SEEDS)
    signals = _spread(circuit, [pins[f'n{q}'] for q in range(4)], [pins[f's{q}'] for q in range(4)])
    propagate = compile_cell(circuit, pins, dict(zip(_REACHED, signals, strict=True)),
                             size=(21, 11), facing=_LINK | _SEAM)
    circuit = Circuit()
    pins = _inputs(circuit, _REACHED)
    pack = compile_cell(circuit, pins, {'reached': _marks(circuit, tuple(pins.values()))},
                        size=(18, 12), facing=_LINK | {'reached': (10, 1)})
    return propagate, pack


def build(output, *, split=False):
    """每行是一份真实行闭包和标志编码，入口不复用同一个测试常量。"""
    start = perf_counter()
    propagate, pack = _templates()
    template_seconds = perf_counter() - start
    rows, inputs, outputs = [], [], {}
    for i in range(1 if split else 3):
        fields = {name: f'row{i}_{name}' for name in _SEEDS}
        inputs.extend(fields.values())
        propagate_name = f'spread{i}'
        pack_name = f'pack{i}'
        spread_instance = Instance(propagate_name, propagate, fields)
        pack_instance = Instance(pack_name, pack, {name: f'{propagate_name}.{name}' for name in _REACHED})
        if split:
            rows.extend(((spread_instance,), (pack_instance,)))
        else:
            rows.append((spread_instance, pack_instance))
        outputs[f'reached{i}'] = f'{pack_name}.reached'
    result = assemble(rows, inputs=inputs, outputs=outputs, row_pitch=60 if split else 20)
    build_seconds = perf_counter() - start
    _write_blueprint(result.document, result.report, output)
    verify_start = perf_counter()
    document = decode(output.read_text(encoding='utf-8')).body
    manifest = json.loads(output.with_suffix('.json').read_text(encoding='utf-8'))
    proof = result.verify(document, manifest)
    verify_seconds = perf_counter() - verify_start
    measures = []
    for i, board in enumerate(document['Entries']):
        measured = _board(i, board, board['B']['Entries'])
        measures.append({'foundation': measured['size'], 'islands': measured['islands'],
                         'entries': measured['buildings'], 'density': measured['density'],
                         'layers': {k: v * 3 / measured['capacity'] for k, v in measured['layers'].items()},
                         'wire_share': measured['wire_cells'] / measured['cells'], 'radios': measured['radios']})
    cells = {}
    for name, cell in (('spread', propagate), ('pack', pack)):
        occupied = {pt for entry in cell.entries for pt in _footprint(entry, _kind(entry))}
        cells[name] = {'size': cell.size, 'entries': len(cell.entries), 'logic_and_virtual': len(cell.nodes),
                       'density': len(occupied) / (3 * cell.size[0] * cell.size[1])}
    return {'build_seconds': build_seconds, 'template_seconds': template_seconds,
            'assembly_seconds': build_seconds - template_seconds, 'export_and_verify_seconds': perf_counter() - start,
            'verify_export_seconds': verify_seconds, 'templates': cells, 'boards': measures, 'equivalence': proof}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--split', action='store_true', help='只拼一组元件，核对相邻大板的四线板缝')
    args = parser.parse_args()
    audit = build(args.output, split=args.split)
    evidence = json.dumps(audit, ensure_ascii=False, indent=2)
    args.output.with_suffix('.audit.json').write_text(evidence + '\n', encoding='utf-8')
    print(evidence)


if __name__ == '__main__':
    main()
