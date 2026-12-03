"""装配 R3 来源查表、原色读取、列 A 和列词采样的数据通路。"""

import argparse
import json
from pathlib import Path
from time import perf_counter

from ...blueprint_web.codec import decode
from ..circuit import Circuit, encode_document
from ..compact_audit import audit
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .ported_pin_enum import _timing
from .spec_r3_hybrid import hybrid_merge_cell
from .spec_r3_rom import source_layout
from .spec_r3_sample import sample_layout
from .spec_r3_scan_schedule import schedule_tiles
from .stream_bus import BusStencil
from .stream_bus_register import snapshot_register_cell
from .stream_pack import Instance, assemble_placed, compile_cell


def _bind(positions, source, page):
    return tuple((Instance(instance.name, instance.cell, {name: source.get(net, net)
                                                         for name, net in instance.inputs.items()}), page, x, y)
                 for instance, _, x, y in positions)


_NORTHBOUND = {'remainder': (3, 0), 'top': (5, 0), 'rotated': (3, 1), 'color': (5, 1)}


_GUARD_WORDS = {'word0': (1, 0), 'word1': (2, 0), 'word2': (1, 2), 'word3': (3, 2)}


def _seam_bus(lanes, *, southbound=(), eastbound=None, height=3):
    eastbound = {} if eastbound is None else eastbound
    circuit = Circuit()
    inputs = _inputs(circuit, lanes)
    width = 10 if eastbound else 1 + max(x for x, _ in lanes.values())
    stencil = BusStencil((width, height))
    bottom = height - 1
    for name, (x, level) in lanes.items():
        signal = inputs[name]
        north, south = (name, f'{name}_out') if name in southbound else (f'{name}_out', name)
        stencil.pad(south, signal, (x, bottom, level), 1)
        if name in eastbound:
            y = eastbound[name]
            stencil.trace(signal, (x, bottom, level), (x, y, level), (width - 1, y, level))
            stencil.pad(north, signal, (width - 1, y, level), 0)
        else:
            stencil.trace(signal, (x, bottom, level), (x, 0, level))
            stencil.pad(north, signal, (x, 0, level), 3)
    return stencil.finish(circuit, inputs, {f'{name}_out': signal for name, signal in inputs.items()})


_PHASE_INPUTS = ('p0', 'p1', 'p2', 'armed')


def _phase_slice(bank):
    circuit = Circuit()
    inputs = _inputs(circuit, _PHASE_INPUTS)
    p0, p1, p2, armed = inputs.values()
    n = CornerProgram(circuit)
    if bank == 'a':
        write = n.and_(p2, n.not_(p1), p0)
        load = n.and_(armed, p2, circuit.add('LogicGateXOr', p0, p1))
    else:
        write = n.and_(n.not_(p2), p1, n.not_(p0))
        load = n.and_(armed, n.not_(p2), p1)
    return compile_cell(circuit, inputs, {'keep': n.and_(armed, n.not_(write)), 'load': load}, size=(11, 12))


def _commit_slice():
    circuit = Circuit()
    inputs = _inputs(circuit, ('load', 'run', 'step'))
    load, run, step = inputs.values()
    n = CornerProgram(circuit)
    write = n.and_(load, run)
    return compile_cell(circuit, inputs, {'copy': n.and_(write, n.not_(step)), 'push': n.and_(write, step)},
                        size=(8, 9))


_FIELD_LOADS = ('hold_word', 'capture_column', 'capture_half')


def _field_select():
    circuit = Circuit()
    inputs = _inputs(circuit, ('old', 'new', 'load'))
    value = _choose(circuit, inputs['load'], inputs['new'], inputs['old'])
    return compile_cell(circuit, inputs, {'value': value}, size=(7, 7))


def build(*, with_hybrid_merge=False):
    """让列词与另一列采样从寄存板回接组合核。"""
    sample, sample_inputs, sample_outputs = sample_layout()
    sample = tuple((instance, page, 19 if instance.name == 'start' else x, y) for instance, page, x, y in sample)
    source, source_inputs, source_outputs, foundation = source_layout(with_column=True, east_height=True)
    to_sample = {name: source_outputs[name] for name in ('material', 'column_a', 'half_a')}
    to_sample.update(a_keep='phase_a.keep', a_load='phase_a.load', b_keep='phase_b.keep',
                     copy='commit.copy', push='commit.push')
    phase_pins = {name: name for name in _PHASE_INPUTS}
    clock = ((Instance('phase_a', _phase_slice('a'), phase_pins), 0, 34, 2),
             (Instance('phase_b', _phase_slice('b'), phase_pins), 0, 48, 2),
             (Instance('commit', _commit_slice(), {'load': 'phase_b.load', 'run': 'run', 'step': 'step'}), 0, 62, 2))
    to_source = ({name: sample_outputs[name] for name in ('column_word', 'other_column_a')}
                 | {'word': sample_outputs['column_word']})
    counter = snapshot_register_cell(1)
    address = 'scan_counter.out_f0'
    schedule = ((Instance('scan_counter', counter, {name: to_sample[name] for name in counter.inputs if name != 'f0'}
                          | {'f0': 'scan_next.value'}), 0, 2, 4), *schedule_tiles(address))
    to_sample['new_column'] = 'new_column.value'
    selector = _field_select()
    updates = ('append.word', to_sample.pop('column_a'), to_sample.pop('half_a'))
    field_sources = {'append.word': 'next_word.value', 'column_a': 'next_column.value', 'half_a': 'next_half.value'}
    to_sample.update(field_sources)
    selects = tuple((Instance(f'next_{field}', selector, {'old': updates[i] if i == 0 else f'bank.out_f{i}',
                                                          'new': f'bank.out_f{i}' if i == 0 else updates[i],
                                                          'load': f'{_FIELD_LOADS[i]}.value'}), 0, 34 + 9 * i, 17)
                    for i, field in enumerate(('word', 'column', 'half')))
    inputs = (*_PHASE_INPUTS, 'run', 'step', *(name for name in sample_inputs if name not in to_sample),
              *(name for name in source_inputs if name not in to_source))
    outputs = ({name: net for name, net in source_outputs.items() if name != 'material'}
               | sample_outputs | {'scan_step': address})
    read_lanes = _NORTHBOUND | {'hybrid_corner': (0, 1)}
    read_inputs = {'remaining': (2, 0), 'row': (2, 1)}
    bus = Instance('read_rows', _seam_bus(read_lanes | read_inputs, southbound=read_inputs, eastbound={'color': 0, 'top': 0}),
                   {name: source_outputs[name] for name in read_lanes} | {name: name for name in read_inputs})
    guard_lanes = _GUARD_WORDS | {'hybrid_target': (0, 1), 'rank_color': (0, 2), 'hybrid_prefix': (3, 1)}
    words = Instance('guard_words', _seam_bus(guard_lanes, southbound=guard_lanes, height=8), {name: name for name in guard_lanes})
    outputs.update({name: f'read_rows.{name}_out' for name in read_lanes})
    to_source.update({name: f'guard_words.{name}_out' for name in guard_lanes})
    to_source.update({name: f'read_rows.{name}_out' for name in read_inputs})
    positions = (*clock, *schedule, *selects, *_bind(sample, to_sample, 0), (bus, 0, 63, 30), (words, 0, 45, 25),
                 *_bind(source, to_source, 1))
    if with_hybrid_merge:
        merge = Instance('hybrid_merge', hybrid_merge_cell(),
                         {'previous': 'hybrid_previous', 'corner': outputs.pop('hybrid_corner')})
        inputs += ('hybrid_previous',)
        outputs['hybrid_next_row'] = 'hybrid_merge.next_row'
        positions = ((merge, 0, 61, 14), *positions)
    defer = {net for instance, _, _, _ in positions for net in instance.inputs.values()} | set(outputs.values())
    defer -= {*_PHASE_INPUTS, *to_sample.values(), *updates, *_GUARD_WORDS, 'phase_b.load', 'scan_next.value',
              'rank_color', 'hybrid_target', 'column_word.lower3', 'column_word.upper2',
              *(f'read_rows.{name}_out' for name in read_lanes)}
    assembly = assemble_placed(positions, inputs=inputs, outputs=outputs, foundation=foundation, backfill=True,
                               defer=defer, seam_axis='Y', public_levels={'rotated': 2, 'remainder': 2, 'rank_color': 2, 'word2': 0, 'word3': 2},
                               public_sides=(dict.fromkeys(('hybrid_prefix', 'hybrid_target', 'rank_color',
                                                            'row', 'remaining', *_GUARD_WORDS), 'N') | {'word2': 'E', 'word3': 'E'}),
                               seam_lanes={'channel.material': (50, 1), 'channel.remainder': (49, 0),
                                           'channel.top': (51, 0), 'channel.rotated': (49, 1),
                                           'channel.color': (51, 1),
                                           'read_rows.remaining_out': (48, 0), 'read_rows.row_out': (48, 1)}
                               | {f'guard_words.{name}_out': (28 + x, z) for name, (x, z) in guard_lanes.items()})
    aliases = assembly.circuit.aliases
    aliases[-2:] = [aliases[-2] + aliases[-1]]
    return assembly


def export(output: Path, *, with_hybrid_merge=False):
    start = perf_counter()
    assembly = build(with_hybrid_merge=with_hybrid_merge)
    report = assembly.report | {'component': 'tmam-4q5l-r3-scan-path', 'components': {'sample': [0], 'source': [1]},
                                'corridor_boards': [], 'channels': {'receivers': {}, 'transmitters': {}},
                                'global_radio_endpoints': 0}
    timing = _timing(assembly.document, report, trace=True)
    report['timing'] = {name: timing[name] for name in ('phase_ticks', 'feedback_depth', 'critical_chain')}
    report['master_margin'] = timing['minimum_margin']
    report['scan_protocol'] = {
        'clock': list(_PHASE_INPUTS),
        'run': '0 在 B 组装载相清零，1 允许运行',
        'step': '每个八相周期为 1 时提交当前步，为 0 时保持',
        'scan_step': '空为复位；1..24 每列先扫五原层再取判定；25 为结束',
        'row': '由调用方送入当前原层并旋转待测象限至 q0，空层发空信号',
        'half': '由调用方在半形取样步送入 q0/q1 标准半形',
        'other_column_a': '每对的第一列完成后更新，扫描第二列时保持',
        'first_half_a': '第一半完成后锁存，供调用方与第二半的 half_a 合取',
    }
    if with_hybrid_merge:
        report['component'] = 'tmam-4q5l-r3-scan-hybrid'
        report['hybrid_protocol'] = {
            'hybrid_target': '当前朝向的目标原色单层',
            'hybrid_prefix': '同朝向、保留目标全部晶体的原色单层子集',
            'hybrid_previous': '首步发空信号，后续回传上一步 hybrid_next_row',
            'hybrid_next_row': '并入当前 q0 后顺时针转一角，同时旋转目标和前缀，共走四步恢复原朝向',
        }
    encoded = encode_document(assembly.document)
    sheet = json.dumps(report, ensure_ascii=False, indent=2) + '\n'
    build_seconds = perf_counter() - start
    start = perf_counter()
    proof = assembly.verify(decode(encoded).body, json.loads(sheet))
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
    parser.add_argument('--with-hybrid-merge', action='store_true', help='同板接入四角循环使用的单行合并器')
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('输出须使用 .spz2bp 后缀')
    result = export(args.output, with_hybrid_merge=args.with_hybrid_merge)
    print(json.dumps({key: result[key] for key in ('compact_pass', 'violations', 'equivalence')}, ensure_ascii=False))


if __name__ == '__main__':
    main()
