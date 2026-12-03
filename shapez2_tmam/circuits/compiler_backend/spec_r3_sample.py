"""R3 原色列词累积与双列判定采样的有线时序试排。"""

import argparse
import json
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ..circuit import Circuit, encode_document
from ..compact_audit import audit
from .ported_direct_root import _inputs
from .ported_pin_enum import _timing
from .spec_r3_scan_word import append_marker_cell, marker_cell
from .stream_bus import BusStencil
from .stream_bus_register import snapshot_register_cell
from .stream_pack import Instance, assemble_placed

_CONTROL = ('a_keep', 'a_load', 'copy', 'b_keep', 'push')
_FIELDS = ('column_word', 'other_column_a', 'first_half_a')


def _column_start_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('previous', 'new_column'))
    previous, new_column = inputs.values()
    stencil = BusStencil((5, 5))
    keep = circuit.add('LogicGateNot', new_column)
    value = circuit.add('LogicGateIf', previous, keep)
    stencil.gate(circuit, keep.node, (2, 1, 0), rotation=1)
    stencil.gate(circuit, value.node, (2, 3, 0))
    stencil.pad('new_column', new_column, (2, 0, 0), 3)
    stencil.board.wire((2, 0, 0), new_column, 1)
    stencil.board.wire((2, 2, 0), keep, 3)
    stencil.board.wire((2, 2, 0), keep, 1)
    stencil.pad('previous', previous, (0, 3, 0), 2)
    stencil.trace(previous, (0, 3, 0), (1, 3, 0))
    stencil.board.wire((1, 3, 0), previous, 0)
    stencil.board.wire((3, 3, 0), value, 2)
    stencil.trace(value, (3, 3, 0), (4, 3, 0))
    stencil.pad('previous_out', value, (4, 3, 0), 0)
    return stencil.finish(circuit, inputs, {'previous_out': value})


def sample_layout(*, keep_first_word=False, packed_columns=False):
    """提供列词回授与成组采样，材料词半形额外保留每对的首列词。"""
    fields = (*_FIELDS, 'first_word') if keep_first_word else _FIELDS
    if packed_columns and not keep_first_word:
        raise ValueError('四列材料词与首列词共用同一寄存阵')
    east_inputs = (2, 3, 4) if packed_columns else (1, 2, 3)
    bank = (snapshot_register_cell(len(fields) + packed_columns, east_inputs=east_inputs, separate_commit=2)
            if keep_first_word else snapshot_register_cell(len(fields)))
    inputs = (*_CONTROL, 'new_column', 'material', 'column_a', 'half_a')
    extra = {'f3': 'first_word'} if keep_first_word else {}
    if keep_first_word:
        inputs += ('first_word',)
        inputs += ('field_copy', 'field_push')
        extra |= {name: name for name in ('field_copy', 'field_push')}
    if packed_columns:
        extra['f4'] = 'columns_write.value'
    outputs = {name: f'bank.out_f{i}' for i, name in enumerate(fields)}
    placements = (
        (Instance('bank', bank, {name: name for name in _CONTROL}
                  | {'f0': 'append.word', 'f1': 'column_a', 'f2': 'half_a'} | extra), 0, 12, 6),
        (Instance('marker', marker_cell(), {'key': 'material'}), 0,
         *((26, 18) if keep_first_word else (24, 12))),
        (Instance('start', _column_start_cell(), {'previous': 'bank.out_f0', 'new_column': 'new_column'}), 0, 4, 23),
        (Instance('append', append_marker_cell(), {'previous': 'start.previous_out', 'marker': 'marker.value',
                                      'new_column': 'new_column'}),
         0, 24, 28 if keep_first_word else 23),
    )
    return placements, inputs, outputs


def build():
    """拼贴列词回授与三路成组采样，五条 A/B 控制线由外部提供。"""
    placements, inputs, outputs = sample_layout()
    assembly = assemble_placed(placements, inputs=inputs, outputs=outputs, foundation='Foundation_2x2', backfill=True)
    report = assembly.report | {'component': 'r3-sample-preview', 'components': {'sample': [0]},
                                'corridor_boards': [], 'channels': {'receivers': {}, 'transmitters': {}},
                                'global_radio_endpoints': 0}
    timing = _timing(assembly.document, report, trace=True)
    report['timing'] = {name: timing[name] for name in ('phase_ticks', 'feedback_depth', 'critical_chain')}
    report['master_margin'] = timing['minimum_margin']
    report['sampling'] = {
        'new_column': '装载 B 组时置 1，清除追加前的旧列词，当前材料成为底层标记',
        'material': 'Analyze 的 q0 材料输出；每个原层均采样一次，空角追加 Cu 标记',
        'column_a': '随本次 B 组装载提交的另一列判定',
        'half_a': '随本次 B 组装载提交的首半形判定',
        'bank_controls': list(_CONTROL),
    }
    return assembly, report


def export(output):
    start = perf_counter()
    assembly, report = build()
    encoded = encode_document(assembly.document)
    sheet = json.dumps(report, ensure_ascii=False, indent=2) + '\n'
    build_seconds = perf_counter() - start
    start = perf_counter()
    proof = assembly.verify(decode(encoded).body, json.loads(sheet))
    if proof['unloaded_wire_entries']:
        raise ValueError('采样板含未接通的导线')
    verify_seconds = perf_counter() - start
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(encoded + '\n', encoding='utf8')
    interface = output.with_suffix('.json')
    interface.write_text(sheet, encoding='utf8')
    result = audit(output, interface, scope='r3-sequential')
    result.update(build_seconds=build_seconds, verify_seconds=verify_seconds, equivalence=proof)
    output.with_suffix('.audit.json').write_text(json.dumps(result, ensure_ascii=False, indent=2) + '\n',
                                                 encoding='utf8')
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('采样板输出须使用 .spz2bp 后缀')
    result = export(args.output)
    print(json.dumps({key: result[key] for key in ('compact_pass', 'violations', 'equivalence')}, ensure_ascii=False))


if __name__ == '__main__':
    main()
