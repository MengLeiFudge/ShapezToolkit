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
from .spec_r3_half_words import half_word_tiles
from .spec_r3_hybrid import PORTS as HYBRID_INPUTS, hybrid_corner_cell, hybrid_merge_cell
from .spec_r3_hybrid_loop import hybrid_tiles
from .spec_r3_pla import pair_cell
from .spec_r3_prefix import HEIGHTS, retained_tiles
from .spec_r3_rom import merge_source_payload, source_layout
from .spec_r3_sample import sample_layout
from .spec_r3_scan_columns import PACKED_COLUMNS, capture_tiles
from .spec_r3_scan_commit import scan_commit_cell
from .spec_r3_scan_inputs import INPUTS as ORDER_INPUTS, ROW_INPUTS, order_tiles
from .spec_r3_scan_schedule import _HYBRID_STOP, _STOP, schedule_tiles
from .spec_r3_target import target_row_tiles
from .stream_bus import BusStencil
from .stream_bus_register import snapshot_register_cell
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell, turn_cell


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


_GRID = ((0, 1), (1, 1), (1, 2), (0, 2), (1, 0))
_GRID_POSITIONS = {
    'order_rows': (25, 2), 'phase_b': (1, 1),
    'bank': (17, 6), 'hold_word': (16, 22), 'start': (49, 27), 'marker': (55, 17), 'append': (55, 28),
    'next_word': (40, 23), 'next_column': (47, 17), 'next_first_word': (32, 1),
    'capture_column': (45, 1), 'capture_half': (54, 2), 'commit': (32, 11),
    'scan_counter': (5, 4), 'scan_next': (5, 18), 'pairs': (54, 4),
    'hybrid_bank': (55, 1), 'hybrid_acc': (64, 1), 'hybrid_turn': (65, 12),
    'hybrid_init': (12, 10), 'hybrid_done': (70, 5), 'hybrid_raw': (1, 10),
    'hybrid_prefix': (2, 17), 'hybrid_diff': (55, 25), 'hybrid_merge': (63, 25),
}


def _grid_positions(positions, address: str, column_a: str, *, with_retained_row=False):
    """把保晶判据放到采样板北边，原色组合核留在采样板南边。"""
    lanes = {name: (i, i) for i, name in enumerate(('address', 'copy', 'push'))}
    signals: dict[str, str] = dict(zip(lanes, (address, 'commit.copy', 'commit.push'), strict=True))
    relay = Instance('hybrid_control', _seam_bus(lanes, southbound=lanes), signals)
    hybrid_control = {net: f'hybrid_control.{name}_out' for name, net in signals.items()}
    if with_retained_row:
        hybrid_control.update(hybrid_target='hybrid_order_row.value', hybrid_prefix='prefix_projection.value')
    live = Instance('live_column', _seam_bus({'support': (0, 1)}), {'support': column_a})
    half = half_word_tiles('bank.out_f3', 'bank.out_f0', 'bank.out_f1', 'live_column.support_out', page=4)
    records = ((None, 1), *((s, min(s + 1, _HYBRID_STOP)) for s in range(1, _HYBRID_STOP + 1)))
    replacements = {
        'pairs': pair_cell(north_inputs=True, east_word3=True, north_comb=True),
        'scan_next': lookup_cell(records, size=(10, 14), key_pad=(8, 0), result_pad=(0, 0)),
    }
    tiles = []
    for tile, page, x, y in positions:
        if tile.name in replacements:
            tile = Instance(tile.name, replacements[tile.name], tile.inputs)
        if tile.name in ('order_rows', 'scan_counter'):
            tile = Instance(tile.name, turn_cell(tile.cell), tile.inputs)
        if tile.name.startswith('hybrid_'):
            tile = Instance(tile.name, tile.cell, {name: hybrid_control.get(net, net)
                                                 for name, net in tile.inputs.items()})
            page = 3
        tiles.append((tile, page, *_GRID_POSITIONS.get(tile.name, (x, y))))
    # 2×4 平台的建筑内框为 74×34，把半形拆列入口翻向南缝。
    tiles.extend((Instance(tile.name, turn_cell(tile.cell), tile.inputs), page,
                  74 - x - tile.cell.size[0], 34 - y - tile.cell.size[1])
                 for tile, page, x, y in half)
    if with_retained_row:
        row = Instance('hybrid_order_row', slot_select_cell(range(1, 6), north=True),
                       {'address': 'hybrid_level'} | {f'slot{i}': f'order.out_f{i}' for i in range(5)})
        tiles.append((row, 3, 18, 2))
        tiles.extend(retained_tiles(HEIGHTS, 'hybrid_level', page=3, x=24, y=18))
    return (*tiles, (relay, 0, 29, 27), (live, 1, 70, 23))


_PHASE_INPUTS = ('p0', 'p1', 'p2', 'armed')


def _phase_slice(bank, *, split_outputs=False, north_inputs=False):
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
    facing = {'keep': (7, 2, 'S'), 'load': (7, 0, 'N')} if split_outputs else None
    if north_inputs:
        facing = {name: (3 + i, i % 3, 'N') for i, name in enumerate(_PHASE_INPUTS)}
    return compile_cell(circuit, inputs, {'keep': n.and_(armed, n.not_(write)), 'load': load}, size=(11, 12),
                        facing=facing)

_FIELD_LOADS = ('hold_word', 'capture_column', 'capture_half')


def _field_select():
    circuit = Circuit()
    inputs = _inputs(circuit, ('old', 'new', 'load'))
    value = _choose(circuit, inputs['load'], inputs['new'], inputs['old'])
    return compile_cell(circuit, inputs, {'value': value}, size=(7, 7))


def build(*, with_hybrid_merge=False, with_order_bank=False, with_target=False, with_hybrid_loop=False,
          with_retained_row=False, with_packed_columns=False):
    """让列词与另一列采样从寄存板回接组合核。"""
    with_retained_row |= with_packed_columns
    with_hybrid_loop |= with_retained_row
    with_target |= with_hybrid_loop
    with_hybrid_merge |= with_hybrid_loop
    with_order_bank |= with_target
    sample, sample_inputs, sample_outputs = sample_layout(keep_first_word=with_hybrid_loop, packed_columns=with_packed_columns)
    sample = tuple((instance, page, 19 if instance.name == 'start' else x, y) for instance, page, x, y in sample)
    source, source_inputs, source_outputs, foundation = source_layout(
        with_column=True, east_height=True, separate_hybrid=with_hybrid_loop, separate_half=with_hybrid_loop)
    to_sample = {name: source_outputs[name] for name in ('material', 'column_a')}
    to_sample['half_a'] = 'word_half_result.half_a' if with_hybrid_loop else source_outputs['half_a']
    to_sample.update(a_keep='phase_a.keep', a_load='phase_a.load', b_keep='phase_b.keep',
                     copy='commit.copy', push='commit.push')
    phase_pins = {name: name for name in _PHASE_INPUTS}
    phases = (Instance('phase_a', _phase_slice('a', split_outputs=with_hybrid_loop), phase_pins),
              Instance('phase_b', _phase_slice('b', north_inputs=with_hybrid_loop), phase_pins))
    commit_inputs = {'load': 'phase_b.load', 'run': 'run', 'step': 'step'}
    if with_hybrid_loop:
        commit_inputs['capture_half'] = 'capture_half.value'
        to_sample.update({name: f'commit.{name}' for name in ('field_copy', 'field_push')})
    commit = Instance('commit', scan_commit_cell(capture_half=with_hybrid_loop, bank_edge=with_hybrid_loop), commit_inputs)
    to_source = ({name: sample_outputs[name] for name in ('column_word', 'other_column_a')}
                 | {'word': sample_outputs['column_word']})
    counter = snapshot_register_cell(1)
    address = 'scan_counter.out_f0'
    schedule = ((Instance('scan_counter', counter, {name: to_sample[name] for name in counter.inputs if name != 'f0'}
                          | {'f0': 'scan_next.value'}), 0, 2, 4),
                *((tile, page, *((40, y) if with_target and tile.name == 'capture_column' else
                                  (60, 12) if with_hybrid_loop and tile.name == 'new_column' else (x, y)))
                  for tile, page, x, y in schedule_tiles(address, with_hybrid_loop=with_hybrid_loop)))
    to_sample['new_column'] = 'new_column.value'
    selector = _field_select()
    updates = ('append.word', to_sample.pop('column_a'))
    to_sample.update({'append.word': 'next_word.value', 'column_a': 'next_column.value'})
    fields = ('word', 'column')
    if not with_hybrid_loop:
        updates += (to_sample['half_a'],)
        to_sample['half_a'] = 'next_half.value'
        fields += ('half',)
    selects = []
    for i, field in enumerate(fields):
        pins = {'old': updates[i] if i == 0 else f'bank.out_f{i}',
                'new': f'bank.out_f{i}' if i == 0 else updates[i], 'load': f'{_FIELD_LOADS[i]}.value'}
        position = (32, 20) if with_target and i == 0 else (34 + 9 * i, 17)
        selects.append((Instance(f'next_{field}', selector, pins), 0, *position))
    if with_hybrid_loop:
        to_sample['first_word'] = 'next_first_word.value'
        selects.append((Instance('next_first_word', selector,
                                 {'new': 'bank.out_f0', 'old': 'bank.out_f3', 'load': 'capture_column.value'}),
                        0, 41, 10))
    inputs = (*_PHASE_INPUTS, 'run', 'step', *(name for name in sample_inputs if name not in to_sample),
              *(name for name in source_inputs if name not in to_source))
    outputs = ({name: net for name, net in source_outputs.items() if name != 'material'}
               | sample_outputs | {'scan_step': address})
    if with_hybrid_loop:
        outputs['half_a'] = 'word_half_result.half_a'
        del outputs['first_word']
    read_lanes = _NORTHBOUND if with_hybrid_loop else _NORTHBOUND | {'hybrid_corner': (0, 1)}
    read_inputs = {'remaining': (2, 0), 'row': (2, 1)}
    read_sources = {name: name for name in read_inputs}
    if with_order_bank:
        order_inputs = (*ROW_INPUTS, 'capture_order') if with_hybrid_loop else ORDER_INPUTS
        inputs = (*(name for name in inputs if name not in ('row', 'half')), *order_inputs)
        read_sources['row'] = 'order_rotate_opposite.value'
    bus = Instance('read_rows', _seam_bus(read_lanes | read_inputs, southbound=read_inputs, eastbound={'color': 0, 'top': 0}),
                   {name: source_outputs[name] for name in read_lanes} | read_sources)
    guard_lanes = {}
    guard_bus = ()
    if not with_hybrid_loop:
        # 旧版的公开端口顺序也用于生成接线图。
        guard_lanes = _GUARD_WORDS | {'hybrid_target': (0, 1), 'rank_color': (0, 2), 'hybrid_prefix': (3, 1)}
        guard_sources = {name: name for name in guard_lanes}
        if with_order_bank:
            guard_lanes['half'] = (0, 0)
            guard_sources['half'] = 'order_half.value'
            guard_sources.update({name: f'order_words.{name}_out' for name in ('word1', 'word2', 'word3')})
        words = Instance('guard_words', _seam_bus(guard_lanes, southbound=guard_lanes, height=8), guard_sources)
        guard_bus = ((words, 0, 45, 25),)
        to_source.update({name: f'guard_words.{name}_out' for name in guard_lanes})
    outputs.update({name: f'read_rows.{name}_out' for name in read_lanes})
    to_source.update({name: f'read_rows.{name}_out' for name in read_inputs})
    commit_position = (31, 10) if with_hybrid_loop else (62, 2)
    positions = ((commit, 0, *commit_position), *schedule, *selects, *_bind(sample, to_sample, 0),
                 (bus, 0, 63, 30), *guard_bus,
                 *_bind(source, to_source, 1))
    if not with_order_bank:
        positions = ((phases[0], 0, 34, 2), (phases[1], 0, 48, 2), *positions)
    if with_hybrid_merge and not with_hybrid_loop:
        merge = Instance('hybrid_merge', hybrid_merge_cell(),
                         {'previous': 'hybrid_previous', 'corner': outputs.pop('hybrid_corner')})
        inputs += ('hybrid_previous',)
        outputs['hybrid_next_row'] = 'hybrid_merge.next_row'
        positions = ((merge, 0, 61, 14), *positions)
    decoder, decoded_rows = target_row_tiles(beside_bank=with_hybrid_loop) if with_target else ((), {})
    if with_target:
        inputs = (*(name for name in inputs if name not in ROW_INPUTS), 'target')
    order_word_lanes = {'word1': (2, 0), 'word2': (3, 1), 'word3': (3, 2)}
    if with_order_bank:
        # 在上板就地译码八相控制，板缝只转发寄存器装载和保持线。
        word_bus = ()
        if not with_hybrid_loop:
            word_bus = ((Instance('order_words', _seam_bus(order_word_lanes, southbound=order_word_lanes),
                                 {name: name for name in order_word_lanes}), 0, 45, 30),)
        order = _bind(order_tiles(address, with_halves=not with_hybrid_loop), decoded_rows, 0)
        extra_tiles = ()
        phase_a_position, phase_b_position = (16, 19), (2, 1)
        if with_hybrid_loop:
            phase_a_position = (17, 19)
            # 解包器与订单寄存阵共用西北板，五个原层直接送入本板锁存。
            extra_tiles = decoder
            decoder = ()
            corner = Instance('hybrid_diff', hybrid_corner_cell(), dict(zip(
                HYBRID_INPUTS, ('hybrid_bank.out_f1', 'hybrid_bank.out_f2'), strict=True)))
            merge = Instance('hybrid_merge', hybrid_merge_cell(compact=True),
                             {'previous': 'hybrid_bank.out_f0', 'corner': 'hybrid_diff.hybrid_corner'})
            order = (*order, *hybrid_tiles(address), (corner, 0, 1, 8), (merge, 0, 9, 8))
            inputs += (*HEIGHTS, 'hybrid_level') if with_retained_row else HYBRID_INPUTS
            outputs['hybrid_result'] = 'hybrid_bank.out_f0'
        positions = (*order,
                     *word_bus, (phases[0], 0, *phase_a_position), (phases[1], 0, *phase_b_position),
                     *((tile, page + 1, x, y) for tile, page, x, y in (*positions, *decoder)), *extra_tiles)
        # 列词和第一列判定走回授，测试从对应寄存器的观测点读取。
        del outputs['column_word'], outputs['other_column_a']
    defer = {net for instance, _, _, _ in positions for net in instance.inputs.values()} | set(outputs.values())
    defer -= {*_PHASE_INPUTS, *to_sample.values(), *updates, *_GUARD_WORDS, 'phase_b.load', 'scan_next.value',
              'rank_color', 'hybrid_target', 'column_word.lower3', 'column_word.upper2',
              *(f'read_rows.{name}_out' for name in read_lanes)}
    if with_order_bank:
        defer -= {*ORDER_INPUTS, 'order_layer.value', 'order_rotate_opposite.value', 'order_half.value', address}
    public_sides = (dict.fromkeys((*ORDER_INPUTS, *_PHASE_INPUTS), 'W')
                    | dict.fromkeys(('half0', 'half1', 'capture_order'), 'E')
                    | dict.fromkeys(('word2', 'word3'), 'N') if with_order_bank else (
        dict.fromkeys(('hybrid_prefix', 'hybrid_target', 'rank_color', 'row', 'remaining', *_GUARD_WORDS), 'N')
        | {'word2': 'E', 'word3': 'E'}
    ))
    route_first = ('guard_words.word0_out', 'last.value', 'order_opposite.value', 'order_rows.value',
                   'order_rotate_odd.value', 'commit.push', 'commit.copy', *_PHASE_INPUTS,
                   'phase_a.load', 'phase_a.keep', 'phase_b.keep', 'order_half.value', 'order_rotate_opposite.value',
                   'order_words.word1_out', 'order_words.word2_out', 'order_words.word3_out') if with_order_bank else ()
    if with_target:
        public_sides['target'] = 'E'
        words_first = tuple(f'order_words.{name}_out' for name in order_word_lanes)
        route_first = (*words_first, *decoded_rows.values(),
                       *(name for name in route_first if name not in words_first), 'target')
    if with_hybrid_loop:
        positions = _grid_positions(positions, address, source_outputs['column_a'], with_retained_row=with_retained_row)
        if with_packed_columns:
            positions = (*positions, *capture_tiles(address, sample_outputs['column_word'], page=1))
            outputs['order_columns'] = PACKED_COLUMNS
        public_sides.update(dict.fromkeys((*_GUARD_WORDS, 'step', 'run', 'half_a'), 'E'))
        public_sides.update(dict.fromkeys(_PHASE_INPUTS, 'N'), armed='W', capture_order='N',
                            hybrid_result='W', target='W')
        if with_retained_row:
            public_sides.update(dict.fromkeys((*HEIGHTS, 'hybrid_level'), 'S'))
        contacts = tuple((f'{tile.name}.{pin}', page) for tile, page, _, _ in positions
                         if tile.name.startswith('half_contact') for pin in tile.cell.outputs)
        grid_first = (('step', 1), ('run', 1), ('word3', 2), ('bank.out_f3', 1), (address, 1),
                      ('phase_b.keep', 1), ('scan_next.value', 1), 'peel2.row', 'phase_b.load',
                      address, 'channel.material', 'next_first_word.value', 'next_column.value')
        loop_first = ('commit.copy', 'commit.push', 'hybrid_prefix.value', 'peel1.remaining', address,
                      'peel2.row', 'phase_a.load', 'hybrid_acc.value', 'p2', 'p0', 'p1', 'armed', 'phase_b.keep',
                      'hybrid_bank.out_f0', *(net for net, _ in contacts), *decoded_rows.values(), 'phase_a.keep',
                      'hybrid_bank.out_f1', 'hybrid_bank.out_f2')
        projection_first = ()
        if with_retained_row:
            projection_first = (*(f'prefix_mask.mask{q}' for q in range(4)), 'hybrid_level',
                                'prefix_projection.value', 'hybrid_order_row.value')
        if with_packed_columns:
            sample_first = ('next_word.value', 'bank.out_f0', 'phase_a.keep', 'phase_a.load', 'phase_b.keep',
                            'next_column.value', 'next_first_word.value')
            grid_first = (*((name, 1) for name in sample_first), 'columns_write.value', PACKED_COLUMNS,
                          'columns_append.value', *grid_first)
        route_first = tuple(dict.fromkeys((*contacts, *grid_first, *projection_first, *loop_first, *route_first)))
    assembly = assemble_placed(positions, inputs=inputs, outputs=outputs, foundation=foundation, backfill=True,
                               defer=defer, seam_axis='Y',
                               grid=_GRID if with_hybrid_loop else None,
                               route_budget=3600 if with_hybrid_loop else 1200,
                               route_first=route_first,
                               public_levels={'rotated': 2, 'remainder': 2, 'rank_color': 2, 'word2': 0, 'word3': 2}
                               | ({'half1': 2} if with_order_bank and not with_hybrid_loop else {})
                               | ({'word1': 1, 'word2': 1} if with_order_bank else {}),
                               public_sides=public_sides,
                               seam_lanes={'channel.material': (50, 1), 'channel.remainder': (49, 0),
                                           'channel.top': (51, 0), 'channel.rotated': (49, 1),
                                           'channel.color': (51, 1),
                                           'read_rows.remaining_out': (48, 0), 'read_rows.row_out': (48, 1)}
                               | ({'order_half.value': (28, 0), 'order_rotate_opposite.value': (48, 1),
                                   'phase_a.load': (28, 1), 'phase_a.keep': (29, 2), 'phase_b.load': (48, 2), 'phase_b.keep': (49, 2)}
                                  | {f'order_words.{name}_out': (28 + x, level)
                                     for name, (x, level) in order_word_lanes.items()}
                                  if with_order_bank and not with_hybrid_loop else {})
                               | {f'guard_words.{name}_out': (28 + x, z) for name, (x, z) in guard_lanes.items()})
    merge_source_payload(assembly, positions)
    return assembly


def export(output: Path, *, with_hybrid_merge=False, with_order_bank=False, with_target=False, with_hybrid_loop=False,
           with_retained_row=False, with_packed_columns=False):
    start = perf_counter()
    with_retained_row |= with_packed_columns
    with_hybrid_loop |= with_retained_row
    with_target |= with_hybrid_loop
    with_hybrid_merge |= with_hybrid_loop
    with_order_bank |= with_target
    assembly = build(with_hybrid_merge=with_hybrid_merge, with_order_bank=with_order_bank, with_target=with_target,
                     with_hybrid_loop=with_hybrid_loop, with_retained_row=with_retained_row,
                     with_packed_columns=with_packed_columns)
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
    if with_order_bank:
        report['components'] = {'order': [0], 'sample': [1], 'source': [2]}
        if with_hybrid_loop:
            report['components'].update(hybrid=[3], half_words=[4])
        report['component'] += '-order'
        protocol = report['scan_protocol']
        del protocol['row'], protocol['half']
        protocol.update(
            column_word='列词回授可从 bank.a_f0 观测',
            other_column_a='第一列判定在 bank.a_f1，扫描第二列时保持',
            capture_order='在八相周期内保持 1，将五个原层和两份标准半形同时装入 B 组',
            original_rows='row0..4 是底到顶的原色固定层；空层发空信号',
            standard_halves='half0/half1 为两份已转到 q0/q1 的标准半形；扫描中由内部步数切换',
        )
    if with_target:
        report['component'] += '-target'
        report['scan_protocol']['original_rows'] = 'target 在采样前解包为固定五个原层，保留原色和空层'
    if with_hybrid_loop:
        report['component'] += '-hybrid-loop'
        protocol = report['scan_protocol']
        del protocol['standard_halves']
        protocol['capture_order'] = '在八相周期内保持 1，将五个固定原层同时装入 B 组'
        protocol['half_a'] = '每对首列词保存在 bank.a_f3，读取第二列时用两条材料词判定原层支撑'
        report['scan_protocol']['scan_step'] = f'{_STOP} 开始四角差分，{_HYBRID_STOP} 完成并保持'
        report['hybrid_protocol'] = {
            'hybrid_target': '首次角循环前锁存目标原色单层',
            'hybrid_prefix': '同朝向、保留目标全部晶体的原色单层子集',
            'hybrid_result': f'scan_step={_HYBRID_STOP} 后读取四角差分，已转回原朝向',
        }
    if with_retained_row:
        report['component'] += '-retained-row'
        report['hybrid_protocol'] = {
            'hybrid_level': '1..5 选定冻结订单的一层，与 h0..3 一起在步 24 保持稳定',
            'h0..3': '四角已保留前缀高度，范围 0..5',
            'hybrid_result': f'步 {_HYBRID_STOP} 后读取目标行中未保留的单层上料',
        }
    if with_packed_columns:
        report['component'] += '-packed-columns'
        report['scan_protocol']['order_columns'] = (
            '步 25 起读取按 q0..3 对齐的五层材料形，Cu/Ru/Su/Wu 为无料/普通/针/晶体标记'
        )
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
    parser.add_argument('--with-order-bank', action='store_true', help='加入由扫描游标读取的五行与双半形寄存板')
    parser.add_argument('--from-target', action='store_true', help='从原始目标解包五个固定原层并接入寄存阵')
    parser.add_argument('--with-hybrid-loop', action='store_true', help='用同一游标与寄存阵自动提交四角差分')
    parser.add_argument('--with-retained-row', action='store_true', help='从订单寄存阵和前缀高度生成 Hybrid')
    parser.add_argument('--with-packed-columns', action='store_true', help='在扫描板锁存四列材料词')
    args = parser.parse_args()
    if args.output.suffix != '.spz2bp':
        parser.error('输出须使用 .spz2bp 后缀')
    result = export(args.output, with_hybrid_merge=args.with_hybrid_merge, with_order_bank=args.with_order_bank,
                    with_target=args.from_target, with_hybrid_loop=args.with_hybrid_loop,
                    with_retained_row=args.with_retained_row, with_packed_columns=args.with_packed_columns)
    print(json.dumps({key: result[key] for key in ('compact_pass', 'violations', 'equivalence')}, ensure_ascii=False))


if __name__ == '__main__':
    main()
