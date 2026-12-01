"""以同一组有线寄存器遍历双半形、四角和尾料配方。"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path

from ...synthesis.corner_jobs import corner_job_selector, corner_release_stage
from ...synthesis.corner_release_steps import corner_release_opcode
from ..circuit import Circuit, Literal, Ref
from ..corner_program import CornerProgram
from . import _write_blueprint
from . import ported_leaf_packets as packet
from . import ported_leaf_release as release
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _gate, _lt
from .ported_direct_root import _inputs
from ._leaf_clock import build_clock_strip
from ._leaf_layout import assemble
from ._parallel import compute_scope, ordered_map
from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_kg_support import _board
from .ported_layout import Notch, _Netlist, _layout
from .ported_leaf_snapshot import FIELDS
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _overlap_controls, _place, _timing
from .ported_pin_catalog import _ROWS, _tile
from .ported_s_counter import _bank

_INPUTS = (*_BITS, 'run', 'reset', 'bus_address', 'bus_request', 'bus_ack', *FIELDS)
_OUTPUTS = ('cand_address', *(f'cand_{name}' for name in packet.PACKET), 'leaf_done')
_BANKS = (('job', 'work', 'step'), ('pending', 'present'), ('issued', 'busy', 'ack_armed'))
_STATES = tuple(name for bank in _BANKS for name in bank)
_OPS = ('dense', 'release', 'join', 'append')
_PASSTHROUGH = {('dense', 'a'): 'dense_slot', ('dense', 'b'): 'dense_scratch',
                ('append', 'a'): 'append_lower', ('append', 'b'): 'append_upper',
                ('append', 'base'): 'append_row', ('join', 'b'): 'right', ('dense', 'color'): 'pending'}


def _clock(c, p):
    n = CornerProgram(c)
    active = n.and_(_eq(c, p['run'], _ONE), n.not_(_eq(c, p['reset'], _ONE)), p['armed'])
    clocks = _overlap_controls(c, p | {'enable': p['armed']})
    # B 清除在相位 2 发生，随后由 A 在相位 5 提交。运行握手只控制新值的装载。
    clocks['b_load'] = n.and_(clocks['b_load'], active)
    return clocks | {'active': active}


def _registers(names):
    c = Circuit()
    p = _inputs(c, (*packet.CLOCKS, *(f'next_{name}' for name in names),
                    *(f'{bank}_{name}' for name in names for bank in ('a', 'b'))))
    out, feedback = {}, {}
    for name in names:
        _bank(c, p | {'reset': _ZERO}, out, feedback, name, _NONE, p['next_' + name])
        held = out[f'held_{name}']
        out[name] = held if name in ('pending', 'issued') else _choose(c, _eq(c, held, _NONE), _ZERO, held)
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _ack(c, p):
    n = CornerProgram(c)
    address = p['bus_address']
    issued = p['issued']
    later = _lt(c, issued, address)
    local_confirm = n.and_(p['ack_armed'], _eq(c, p['bus_ack'], _ONE), _eq(c, address, issued))
    retire = n.and_(p['busy'], n.or_(later, local_confirm))
    fresh = n.or_(_eq(c, issued, _NONE), later)
    begin = n.and_(p['active'], n.not_(p['busy']), p['has_packet'], _eq(c, p['bus_request'], _ONE), fresh,
                   _lt(c, packet.MINUS_ONE, address))
    return {'retire': retire, 'begin': begin}


def _bus_state(c, p):
    n = CornerProgram(c)
    ack_low = _eq(c, p['bus_ack'], _ZERO)
    stays = n.and_(p['busy'], n.not_(p['retire']))
    return {'next_issued': _choose(c, p['begin'], p['bus_address'], p['issued']),
            'next_busy': n.or_(p['begin'], stays),
            'next_ack_armed': n.or_(n.and_(p['begin'], ack_low), n.and_(stays, n.or_(p['ack_armed'], ack_low)))}


def _bus_publish(c, p):
    publish = CornerProgram(c).and_(p['active'], p['busy'])
    return {'publish': publish, 'cand_address': _gate(c, 'If', p['issued'], publish),
            'cand_opcode': _gate(c, 'If', p['opcode'], publish)}


def _route(c, p):
    n = CornerProgram(c)
    running = _lt(c, p['job'], Literal(9))
    corner = _eq(c, p['kind'], _ONE)
    corner_end = _eq(c, p['work'], Literal(15))
    enter = n.and_(running, p['terminal'])
    next_corner = n.and_(corner, n.not_(corner_end))
    return {'enter': enter, 'go_job': n.and_(enter, n.not_(next_corner)), 'go_work': n.and_(enter, next_corner),
            'leaf_done': n.and_(p['active'], n.not_(running)), 'keep_step': n.and_(running, n.not_(p['terminal']))}


def _route_step(c, p):
    n = CornerProgram(c)
    empty = n.and_(n.not_(p['busy']), n.not_(p['has_packet']))
    return {'go_step': n.and_(p['keep_step'], n.or_(p['retire'], empty))}


def _route_next(c, p):
    return {'next_job': _choose(c, p['go_job'], p['job_next'], p['job']),
            'next_work': _choose(c, p['go_job'], _ZERO, _choose(c, p['go_work'], p['work_next'], p['work'])),
            'next_step': _choose(c, p['enter'], _ZERO, _choose(c, p['go_step'], p['step_next'], p['step']))}


def _stream(c, p):
    n = CornerProgram(c)
    dense = _eq(c, p['selector'], _ONE)
    append = _eq(c, p['selector'], Literal(4))
    end_pair = n.and_(append, n.not_(p['load']), n.not_(_eq(c, p['append_row'], _NONE)))
    dense_layer = n.and_(dense, _eq(c, p['phase'], Literal(2)))
    loaded = n.and_(p['go_step'], n.or_(end_pair, n.and_(dense_layer, n.not_(_eq(c, p['dense_row'], _NONE)))))
    dye = packet.call(c, 'column_build', 'dense_column_pending', p, source=_NONE, row=p['dense_row'])
    return {'next_pending': _choose(c, p['enter'], _NONE, _choose(c, n.and_(p['go_step'], dense_layer), dye, p['pending'])),
            'next_present': n.and_(n.not_(p['enter']), n.or_(p['present'], loaded))}


def _append_slots(c, p):
    n = CornerProgram(c)
    is_corner = _eq(c, p['kind'], _ONE)
    has_lower = n.or_(p['present'], _lt(c, packet.MINUS_ONE, _choose(c, is_corner, p['append_initial'], p['left'])))
    return {'append_lower': _choose(c, is_corner, p['corner_lower'], p['destination']),
            'append_upper': _choose(c, is_corner, p['corner_upper'], p['right']), 'has_lower': has_lower}


def _opcode(c, p):
    n = CornerProgram(c)
    opcode = packet.indexed(c, p['selector'], (_ZERO, *(p[f'{role}_opcode'] for role in _OPS)))
    opcode = _gate(c, 'If', opcode, n.not_(p['terminal']))
    return {'opcode': opcode, 'has_packet': _lt(c, _ZERO, opcode)}


def _fields(c, p, names):
    n = CornerProgram(c)
    result = {}
    for field in names:
        if field == 'opcode':
            value = p['opcode']
            used = _ONE
        else:
            operands = (p.get(_PASSTHROUGH.get((role, field), f'{role}_{field}'), _NONE) for role in _OPS)
            value = packet.indexed(c, p['selector'], (_NONE, *operands))
            if field == 'a':
                used = _lt(c, p['opcode'], Literal(14))
            elif field == 'b':
                used = n.or_(*(_eq(c, p['opcode'], Literal(op)) for op in (7, 8, 9)))
            elif field in ('base', 'color'):
                used = _eq(c, p['opcode'], Literal(14 if field == 'base' else 10))
            else:
                used = _ONE
        result[f'cand_{field}'] = _gate(c, 'If', value, p['publish'] if used == _ONE else n.and_(p['publish'], used))
    return result


def _position(c, p):
    position = packet.counters(c, p)
    return position | packet.position(c, p | position)


def _release_word_and_base(c, p):
    word = release.output(c, p)
    return word | packet.release_packet(c, p | word, ('base',))


def _specifications():
    def part(name, inputs, function, *args):
        return name, packet.part(inputs, lambda c, p: function(c, p, *args))

    heights, rows, words = packet.HEIGHTS, packet.ROWS, packet.WORDS
    work = ('work', 'destination', 'highest', 'suspended', 'ccw')
    marks = tuple(f'mark{z}' for z in range(5))
    flags = ('level', 'height', 'highest', 'crystal', 'landing', 'suspended')
    yield part('clock', (*_BITS, 'run', 'reset'), _clock)
    for i, names in enumerate(_BANKS):
        yield f'store_{i}', _registers(names)
    yield part('ack', ('active', 'busy', 'issued', 'has_packet', 'bus_address', 'bus_request', 'bus_ack', 'ack_armed'), _ack)
    yield part('bus_state', ('begin', 'retire', 'bus_address', 'bus_ack', 'issued', 'busy', 'ack_armed'), _bus_state)
    yield part('bus_publish', ('active', 'busy', 'issued', 'opcode'), _bus_publish)
    yield part('route', ('job', 'work', 'kind', 'terminal', 'active'), _route)
    yield part('route_step', ('keep_step', 'retire', 'busy', 'has_packet'), _route_step)
    yield part('route_next', ('job', 'work', 'step', 'go_job', 'go_work', 'go_step', 'enter',
                              'job_next', 'work_next', 'step_next'), _route_next)
    yield part('pair_position', ('job',), packet.pair_position)
    yield part('pair_presence', ('height', *heights), packet.pair_presence)
    yield part('pair_kind', ('job', 'alternate', 'front', 'back', 'column', 'col_present'), packet.pair_kind)
    for side, a, b in (('left', 0, 2), ('right', 1, 3)):
        yield part('pair_' + side, ('job', 'alternate', 'front', 'back', f'h{a}_present', f'h{b}_present'),
                   packet.pair_side, side)
    yield part('column', ('column', *heights, *words), packet.select_column)
    yield part('markers', ('word', 'height'), packet.markers)
    for name in ('crystal', 'highest'):
        yield part(name, marks, lambda c, p, name=name: {name: packet.crystal_gaps(c, p)[name]})
    for name in ('landing', 'suspended', 'pins'):
        yield part(name, (*marks, 'crystal', 'highest'),
                   lambda c, p, name=name: {name: packet.corner_properties(c, p)[name]})
    yield part('far_layer0', ('highest', *marks[:3]), packet.far_layer, (0, 1, 2))
    yield part('ordinary_selector', ('work', 'highest', 'pins', 'empty_below0', 'crystal', 'ordinary_lookup', *marks[3:]),
               lambda c, p: packet.ordinary_selector(c, p | {'far': CornerProgram(c).or_(
                   p['empty_below0'], packet.far_layer(c, p, (3, 4))['empty_below3'],
                   _lt(c, packet.MINUS_ONE, p['crystal']))}))
    yield part('selector', ('kind', 'work', 'suspended', 'highest', 'ccw', 'ordinary_selector',
                            'suspended_selector', 'pair_selector'), packet.selector)
    yield part('dense_params', work, lambda c, p: {name.replace('destination', 'slot'): value for name, value in
                                                  packet.corner_call(c, p, ('dense_destination', 'dense_scratch',
                                                                            'dense_role')).items()})
    yield part('release_params', (*work, 'suspended_release'), lambda c, p: packet.corner_call(
        c, p, ('release_main', 'release_support')) | packet.release_stage(c, p))
    yield part('append_params', work, packet.corner_call, ('append_initial', 'append_mode'))
    yield part('append_slots', (*work, 'kind', 'present', 'append_initial', 'left', 'right'),
               lambda c, p: _append_slots(c, p | {key.replace('append_', 'corner_'): value for key, value in packet.corner_call(
                   c, p, ('append_lower', 'append_upper')).items()}))
    yield part('position', ('dense_level', 'append_level', 'selector', 'suspended'), _position)
    yield part('steps', ('step', 'selector', 'stage'), packet.steps)
    for name, index in (('orig', 'row_index'), ('moved', 'landing'), ('tail', 'level')):
        output = name + '_row' if name != 'tail' else 'tail_original'
        yield part('read_' + name, (index, *rows), packet.select_row, index, output)
    for name, row, index in (('original', 'orig_row', 'row_index'), ('moved', 'moved_row', 'landing'),
                             ('ground', 'row0', None)):
        selected = 'selected_' + name
        yield part('turn_' + name, (row, 'column'), lambda c, p, row=row, selected=selected: {
            selected: packet.turn_column(c, p | {'input_row': p[row]})['selected']})
        yield part('label_' + name, (selected, 'height', *((index,) if index else ())),
                   lambda c, p, selected=selected, name=name, index=index: {name: packet.labels(c, p | {
                       'selected': p[selected], 'index': p[index] if index else _ZERO})['label']})
    yield part('simple_raised', ('level', 'crystal'), packet.raised_source)
    yield part('simple_source', ('original', 'moved', 'level', 'highest', 'landing', 'raised'), packet.ordinary_source)
    yield part('pin_source_select', ('level', 'highest', 'crystal'), packet.pin_source_select)
    yield part('pin_main', ('source_pick', 'ground', 'original', 'moved'), packet.pin_source_row)
    yield part('pin_far', ('original', 'moved', 'ground', *flags), packet.corner_source, 'pin_far', 'pin_corner_base_far')
    for role in ('main', 'far'):
        yield part('base_' + role, ('level', 'height', 'suspended', f'pin_{role}', f'simple_{role}'),
                   packet.corner_base, role)
    yield part('dense_anchor', ('level', 'crystal', 'landing'), lambda c, p: {
        'dense_anchor': packet.call(c, 'corner_feed', '_anchor_row', p)})
    yield part('dense_row', ('main_row', 'far_row', 'dense_role', 'dense_anchor', *flags, 'pins'), packet.dense_row)
    yield part('upper_helper', ('suspended','level','crystal','raised','ccw'), packet.upper_helper)
    yield part('upper_layer', ('helper','original','level','highest','landing','suspended'), packet.upper_layer)
    yield part('corner_append', ('upper', 'level', 'crystal', 'append_mode'),
               lambda c, p: {'corner_append': packet.call(c, 'corner_append_input', 'corner_append_feed', p,
                   crystal_level=p['crystal'], mode=p['append_mode'])})
    for q in range(4):
        if q % 2 == 0:
            yield part(f'tail_cell{q}', ('tail_original', 'level', f'h{q}'), packet.tail_cell, q)
        else:
            yield part(f'tail_half{q-1}', ('tail_original', 'level', f'h{q}', f'tail_cell{q-1}'),
                       lambda c, p, q=q: packet.tail_half(c, p | packet.tail_cell(c, p, q), q-1))
    yield part('append_row', ('corner_append', 'half0', 'half2', 'level', 'kind', 'optional_top'),
               lambda c, p: packet.append_row(c, p | {'tail': packet.call(
                   c, 'layer_methods', 'append_layer', p, lower=p['half0'], upper=p['half2'])}))
    yield part('stream', ('selector', 'load', 'append_row', 'phase', 'dense_row', 'pending', 'present',
                          'go_step', 'enter'), _stream)
    yield part('release_address', ('release_step_code', 'release_stage_code', 'ccw'), release.address)
    yield part('release_word', ('stage', 'step', 'pins', 'release_lookup', 'ccw', 'release_main', 'release_support'),
               _release_word_and_base)
    yield part('dense_flush', ('pending', 'dense_row'), lambda c, p: {'flush': packet.call(
        c, 'column_build', 'dense_column_flush', p, source=_NONE, row=p['dense_row'])})
    yield part('dense_fire', ('phase','flush','present','pending'), packet.dense_fire)
    yield part('dense_layer_opcode', ('phase','dense_row','present'), packet.dense_layer_opcode)
    yield part('join_half', ('step', 'left', 'right', 'join_pair'), packet.join_half)
    yield part('join_word', ('kind', 'step', 'left', 'right', 'join_half'), packet.join_word)
    for role, names, inputs, calculate in (
        ('dense', packet.PACKET, ('phase', 'dense_row', 'pending', 'present', 'dense_slot', 'dense_scratch', 'dense_finish', 'fire', 'layer_opcode'),
         packet.dense_packet),
        ('release', packet.PACKET[1:-1], ('release_word', 'ccw', 'release_main', 'release_support'), packet.release_packet),
        ('join', packet.PACKET[:4], ('join_word', 'left', 'right', 'destination'), packet.join_packet),
        ('append', packet.PACKET[:-1], ('append_row', 'load', 'has_lower', 'append_lower', 'append_upper'), packet.append_packet),
    ):
        fields = tuple(name for name in names if (role, name) not in _PASSTHROUGH and (role, name) != ('release', 'base'))
        merge = {'dense': ('base', 'destination'), 'join': ('a', 'destination'), 'append': ('opcode', 'destination')}
        pair = merge.get(role)
        if pair:
            yield part(f'{role}_{pair[0]}_{pair[1]}', inputs, calculate, pair)
        for field in fields:
            if not pair or field not in pair:
                yield part(f'{role}_{field}', inputs, calculate, (field,))
    yield part('opcode', ('selector', 'terminal', *(f'{r}_opcode' for r in _OPS)), _opcode)
    for field in packet.PACKET[1:]:
        roles = ('dense',) if field == 'color' else _OPS
        fields = tuple(_PASSTHROUGH.get((role, field), f'{role}_{field}') for role in roles
                       if field != 'base' or role != 'join')
        yield part(f'packet_{field}', ('selector', 'publish', 'opcode', *fields), _fields, (field,))


def _split(name, model):
    if len(model.gates) < 12 or model.feedback_units:
        return ()
    inputs = {node: {model.nets[value] for value in gate.inputs if isinstance(value, Ref)}
              for node, gate in model.gates.items()}
    dependencies = {node: set().union(*(model.writers[net] for net in nets)) for node, nets in inputs.items()}
    order = tuple(TopologicalSorter({node: sorted(parents) for node, parents in dependencies.items()}).static_order())
    writers = {net: gates for net, gates in model.writers.items() if gates}
    options = []
    for cut in range(max(6, len(order) // 3), min(len(order) - 5, 2 * len(order) // 3 + 1)):
        left, right = set(order[:cut]), set(order[cut:])
        if any(group & left and group & right for group in writers.values()):
            continue
        terminals = set().union(*(inputs[i] for i in right))
        carried = {net for net in terminals if writers.get(net, set()) & left}
        options.append((len(carried), abs(2 * cut - len(order)), cut, left, right, carried))
    if not options:
        return ()
    _, _, _, left, right, carried = min(options)
    across = {f'{name}_net{net}': net for net in sorted(carried)}
    result = []
    for suffix, nodes, boundary in (('front', left, {}), ('back', right, across)):
        input_nets = set().union(*(inputs[i] for i in nodes))
        ports = {key: net for key, net in model.inputs.items() if net in input_nets}
        outputs = {key: net for key, net in model.outputs.items()
                   if (writers[net] <= nodes if net in writers else suffix == 'back')}
        if suffix == 'front':
            outputs.update(across)
        ports.update(boundary)
        ports.update({key: net for key, net in model.inputs.items() if net in outputs.values()})
        result.append((f'{name}_{suffix}', model.slice(nodes, ports, outputs)))
    return tuple(result)


def _tables():
    yield 'job', 'job_next', range(1, 10)
    yield 'work', 'work_next', range(1, 16)
    yield 'kind', 'pair_selector', (0, 0, 3, 3, 4, 3)
    yield 'work', 'ordinary_lookup', (None, 2, 4, 1, 2)
    yield 'work', 'suspended_selector', tuple(corner_job_selector(i, True, -1, 0, False, True) or None for i in range(16))
    yield 'work', 'suspended_release', tuple(corner_release_stage(i, True) for i in range(16))
    yield 'step', 'step_next', range(1, 21)
    yield 'step', 'phase', (*(i % 3 for i in range(15)), 3, 4, 5, 6, 7)
    yield 'step', 'dense_level', (*(i // 3 for i in range(15)), 4, 4, 4, 4, 4)
    yield 'step', 'append_level', tuple(i // 2 for i in range(10))
    yield 'step', 'load', tuple(int(i % 2 == 0) for i in range(20))
    yield 'step', 'join_pair', (1, 11, 8, 2, 24)
    yield 'phase', 'dense_finish', (None, None, None, None, 4, 1, 4, 2)
    yield 'step', 'release_step_code', tuple(map(release.step_code, range(20)))
    yield 'stage', 'release_stage_code', tuple(map(release.stage_code, range(9)))
    words = {6, *(value for _, value in release.records())}
    yield 'release_word', 'release_opcode', tuple(
        corner_release_opcode(word, False, 0, 3, 4, 5) if word in words else None
        for word in range(max(words) + 1))


def _lookup(key, name, values):
    capacity = len(_ROWS) * 3
    records = tuple((i, value) for i, value in enumerate(values) if value is not None)
    width = (len(records) + capacity - 1) // capacity
    parts, links = {}, []
    for i in range(width):
        lo, hi = i * len(records) // width, (i + 1) * len(records) // width
        board = _tile(records[lo:hi], first=not i, last=i == width - 1)
        parts[f'table{i}'] = (*board, (i, 0))
        if i:
            links.extend((f'table{i-1}', pin, f'table{i}', pin) for pin in ('word', 'page'))
    bp, report = join_components(parts, links)
    report['inputs'] = {key: report['inputs']['table0_word']}
    report['outputs'] = {name: report['outputs'][f'table{width-1}_page']}
    return (bp, report), (width, 1)


def _place_square(model, size):
    origin = -20 * ((size - 1) // 2)
    near, far = origin + 2, origin + 20 * size - 3
    pads = tuple((origin + 20 * j + 8 + i % 4, i // 4) for j in range(size) for i in range(12))
    ports = [Notch(near, offset, z, 'W') for offset, z in pads]
    ports.extend(Notch(offset, near, z, 'N') for offset, z in pads)
    outputs = [Notch(far, offset, z, 'E') for offset, z in pads]
    outputs.extend(Notch(offset, far, z, 'S') for offset, z in pads)
    inputs = dict(zip(model.inputs, ports))
    outputs = dict(zip(model.outputs, outputs))
    if len(inputs) != len(model.inputs) or len(outputs) != len(model.outputs):
        raise ValueError('组合件凹口不足')
    lanes = tuple((origin + (size * 20 - 1) * (i + 1) // 5, i % 3) for i in range(4))
    model.lane_nets = tuple(model.outputs.values())[:len(lanes)]
    return _board(*_layout(model, model.units(), f'Foundation_{size}x{size}', 0, 2, lanes, inputs, outputs,
                           front=3, align_columns=True, route_budget=1800))


def _build_part(task):
    parts = {}
    pending = [task]
    while pending:
        name, model = pending.pop(0)
        control = name.startswith('store_')
        if name.startswith(('ack', 'bus_state', 'route', 'stream')):
            model.feedback_nets = frozenset(model.live)
        # 大块按接口与器件数逐步扩容。输入和输出凹口限制各板的直接扇入。
        first = 1 if len(model.gates) <= 38 else 2 if len(model.gates) <= 78 else 3
        if not control and first < 3 and len(model.inputs) <= 18 and len(model.outputs) <= 6:
            # 两个入口面轮流取口，每三个凹口覆盖三个建筑层。
            spread = tuple((8 + i // 3, i % 3) for i in range(12))
            ports = {key: Notch(2, *spread[i // 2], 'W') if i % 2 == 0
                     else Notch(spread[i // 2][0], 2, spread[i // 2][1], 'N')
                     for i, key in enumerate(model.inputs)}
            outputs = {key: Notch(20 * first - 3, *spread[i], 'E') for i, key in enumerate(model.outputs)}
            try:
                bp = _place(model, width=first, inputs=ports, outputs=outputs, front=2, stride=1)
            except ValueError:
                pass
            else:
                parts[name] = bp, (first, 1)
                continue
        for width in range(first, 5):
            try:
                origin = -20 * ((width - 1) // 2)
                ports = {key: Notch(origin + 2, 8 + i % 4, i // 4, 'W') if i < 12
                         else Notch(origin + 8 + (i - 12) % 4, 2, (i - 12) // 4, 'N')
                         for i, key in enumerate(model.inputs)}
                outputs = {key: Notch(origin + 20 * width - 3, 8 + i % 4, i // 4, 'E')
                           for i, key in enumerate(model.outputs)}
                if control:
                    ports.update({key: Notch(8 + i, 2, 1, 'N') for i, key in enumerate(
                        key for key in model.inputs if key.startswith('next_'))})
                    outputs = {key: Notch(8 + i, 17, 0, 'S') for i, key in enumerate(model.outputs)}
                parts[name] = (_place(model, width=width, inputs=ports, outputs=outputs, control=control,
                                      separate=not control, aligned=True, stride=1, front=3), (width, 1))
                break
            except ValueError as error:
                last = error
        else:
            if not control:
                for size in (2, 3):
                    try:
                        parts[name] = _place_square(model, size), (size, size)
                        break
                    except ValueError as error:
                        last = error
                if name in parts:
                    continue
            split = _split(name, model)
            if not split:
                raise ValueError(f'{name} 未布通：{last}') from last
            pending[:0] = split
    return parts


def _build_parts():
    parts = {name: _lookup(key, name, values) for key, name, values in _tables()}
    parts['release_rom'] = release.build()
    for result in ordered_map(_build_part, _specifications()):
        parts.update(result)
    return parts


@compute_scope()
def build():
    """导出六个宏块组成的有线叶端配方发生器。"""
    parts = {name: orient(bp) for name, (bp, _) in _build_parts().items()}
    clock = packet.part((*_BITS, 'run', 'reset'), _clock)
    registers = tuple((_registers(names), names) for names in _BANKS)
    clock_strip = build_clock_strip(clock, registers, packet.CLOCKS)
    bp, report = assemble(parts, clock_strip, _INPUTS, _OUTPUTS)
    report.update(component='leaf-recipe-gen-wired', clock=_timing(bp, report), feedback_cuts=tuple(report['observe']))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线叶端配方发生器')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        bp, report = build()
        _write_blueprint(bp, report, args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
