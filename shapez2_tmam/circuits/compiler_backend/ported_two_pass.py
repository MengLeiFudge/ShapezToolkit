"""按八相时钟先回放六槽，从成功的冻结状态发起实体提交。"""

import argparse
from functools import partial
from pathlib import Path

from ...mari.blueprint import Wiring, _kind
from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from ..factory_assembly.recipe import MAX_STAGES
from . import _write_blueprint
from ._leaf_floor import LeafFloor
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _gate, _lt, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import footprint, orient
from .ported_layout import Notch, _Netlist
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _overlap_controls, _place, _synchronous_overlap, _timing
from .ported_recipe_count import build_successor
from .ported_recipe_step import build as build_step
from .ported_s_counter import _bank
from .ported_tail_frame_store import _qualify_public
from .virtual_recipe_step import _FIELDS, _SLOT_NAMES


_IDLE, _VIRTUAL, _DRAIN, _PHYSICAL, _COMPLETE, _FAULT = (0, 1, 2, 3, 5, 6)
_PHASES = dict(idle=_IDLE, virtual=_VIRTUAL, waiting=_DRAIN, physical=_PHYSICAL, finished=_COMPLETE, fault=_FAULT)
_CLOCKS = ('a_keep', 'a_load', 'b_keep', 'b_load')
_INPUTS = (*_BITS, 'start', 'feed_request', 'target', 'ext_address', 'ext_request', 'ext_ack', 'ext_reset', 'loaded',
           'clean_confirmed', 'method_done', 'cand_address', *(f'cand_{name}' for name in _FIELDS))
_OUTPUTS = ('finished', 'fault', 'status', 'method_run', 'bus_run', 'bus_reset', 'bus_address', 'bus_request', 'bus_ack',
            'factory_run', 'enable_feed', 'length', 'replay_result', 'accepted', 'packet_tag',
            *(f'out_{name}' for name in _FIELDS))


def _clock(*, synchronous=False):
    def decode(c, p):
        controls = _synchronous_overlap if synchronous else _overlap_controls
        return controls(c, p | {'enable': p['start']})
    return _model((*_BITS, 'start'), decode)


def _memory(initial=_NONE, *, conditional=True, slot=0):
    c = Circuit()
    names = (*_CLOCKS, 'candidate', 'a_value', 'b_value') + (('write',) if conditional else ())
    p = _inputs(c, names + (('prior_empty',) if slot > 1 else ()))
    out, feedback = {}, {}
    incoming = _choose(c, p['write'], p['candidate'], p['a_value']) if conditional else p['candidate']
    _bank(c, p | {'reset': _ZERO}, out, feedback, 'value', _NONE, incoming)
    value = out['held_value']
    out['value'] = value if initial == _NONE else _choose(c, _eq(c, value, _NONE), initial, value)
    if slot:
        empty = _eq(c, value, _NONE)
        out['empty'] = _gate(c, 'And', empty, p['prior_empty']) if slot > 1 else empty
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _flags():
    def decode(c, p):
        n = CornerProgram(c)
        here = {name: _eq(c, p['phase'], Literal(code)) for name, code in _PHASES.items()}
        virtual = n.and_(p['same'], here['virtual'])
        physical = n.and_(p['same'], here['physical'])
        return {'boot': here['idle'], 'virtual': virtual, 'physical': physical,
                'waiting': here['waiting']}
    return _model(('phase', 'same'), decode)


def _classify(max_stages):
    def decode(c, p):
        n = CornerProgram(c)
        address = p['address']
        present = n.not_(_eq(c, address, _NONE))
        duplicate = _eq(c, address, p['last'])
        current = _eq(c, address, p['length'])
        expected = n.and_(current, _lt(c, p['length'], Literal(max_stages)))
        accepted = n.and_(expected, p['valid'], n.not_(_eq(c, p['method_done'], _ONE)))
        return {'commit': n.and_(p['virtual'], accepted),
                'bad': n.and_(present, n.not_(n.or_(duplicate, accepted)))}
    return _model(('virtual', 'address', 'last', 'length', 'valid', 'method_done'), decode)


def _product():
    def check(c, p):
        n = CornerProgram(c)
        full = n.not_(_eq(c, p['slot0'], _NONE))
        return {'product': n.and_(p['empty'], full, _eq(c, p['slot0'], p['frozen']))}
    return _model(('empty', 'slot0', 'frozen'), check)


def _check():
    def decide(c, p):
        n = CornerProgram(c)
        done = _eq(c, p['method_done'], _ONE)
        registered = n.and_(done, p['product'])
        failed = n.or_(p['bad'], n.and_(done, n.not_(p['product'])))
        ok = n.and_(p['virtual'], registered, n.not_(failed))
        error = n.and_(p['virtual'], failed)
        return {'jump': _choice(c, ((Literal(_DRAIN), ok), (Literal(_FAULT), error)))}
    return _model(('virtual', 'method_done', 'product', 'bad'), decide)


def _factory():
    def decide(c, p):
        n = CornerProgram(c)
        ready = n.and_(*(_eq(c, p[name], Literal(value)) for name, value in (
            ('method_done', 0), ('clean_confirmed', 1), ('ext_reset', 1), ('loaded', 0))))
        run = n.and_(ready, p['waiting'])
        loaded = n.and_(p['physical'], _eq(c, p['loaded'], _ONE))
        return {'jump': _choice(c, ((Literal(_PHYSICAL), run), (Literal(_COMPLETE), loaded)))}
    return _model(('waiting', 'physical', 'method_done', 'clean_confirmed', 'ext_reset', 'loaded'), decide)


def _next_phase():
    def decide(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        running = n.and_(_lt(c, _ZERO, phase), _lt(c, phase, Literal(_COMPLETE)))
        lost = n.and_(running, n.not_(p['same']))
        wait = n.and_(_eq(c, p['checked'], _NONE), _eq(c, p['factory'], _NONE), n.not_(p['boot']))
        normal = _choice(c, ((p['checked'], _ONE), (p['factory'], _ONE), (phase, wait), (Literal(_VIRTUAL), p['boot'])))
        return {'next': _choose(c, lost, Literal(_FAULT), normal)}
    return _model(('phase', 'same', 'checked', 'factory', 'boot'), decide)


def _metadata():
    def publish(c, p):
        n = CornerProgram(c)
        finished = _eq(c, p['phase'], Literal(_COMPLETE))
        run = n.or_(p['physical'], finished)
        return {'finished': finished, 'fault': _eq(c, p['phase'], Literal(_FAULT)),
                'factory_run': run, 'method_run': n.or_(p['physical'], p['virtual']),
                'length': _choose(c, run, p['count'], _ZERO), 'replay_result': _gate(c, 'If', p['product'], run),
                'accepted': run, 'enable_feed': _gate(c, 'And', p['feed_request'], finished)}
    return _model(('phase', 'virtual', 'physical', 'feed_request', 'count', 'product'), publish)


def _virtual_bus():
    def publish(c, p):
        n = CornerProgram(c)
        virtual = p['virtual']
        duplicate = _eq(c, p['cand_address'], p['last'])
        return {'address': _gate(c, 'If', p['length'], virtual),
                'ack': _gate(c, 'If', p['last'], n.and_(virtual, duplicate)), 'request': virtual}
    return _model(('virtual', 'length', 'last', 'cand_address'), publish)


def _bus():
    def publish(c, p):
        n = CornerProgram(c)
        physical = p['physical']
        opened = n.and_(physical, _eq(c, p['ext_reset'], _ZERO))
        result = {f'bus_{name}': _choose(c, physical, p[f'ext_{name}'], p[name])
                  for name in ('address', 'request', 'ack')}
        result['bus_run'] = n.or_(p['request'], opened)
        result['bus_reset'] = _choose(c, physical, p['ext_reset'], n.not_(p['request']))
        return result
    return _model(('physical', 'address', 'request', 'ack', 'ext_address', 'ext_request', 'ext_ack', 'ext_reset'), publish)


def _eligible():
    def check(c, p):
        n = CornerProgram(c)
        addr = p['ext_address']
        same = _eq(c, addr, p['cand_address'])
        nonnegative = c.add('LogicGateCompare', addr, _ZERO, config='Ag==')
        keep = n.and_(p['physical'], _eq(c, p['ext_reset'], _ZERO), same, nonnegative, _lt(c, addr, p['length']),
                      _lt(c, _ZERO, p['opcode']))
        return {'eligible': _gate(c, 'If', addr, keep)}
    return _model(('physical', 'ext_reset', 'ext_address', 'cand_address', 'length', 'opcode'), check)


def _packet_field(*, stamp=False):
    c = Circuit()
    names = (*_CLOCKS, 'raw', 'a_value', 'b_value') + (() if stamp else ('eligible', 'publish'))
    p = _inputs(c, names)
    out, feedback = {}, {}
    # 实体字段先随地址采样，整组六字段相等后才发布标签。
    capture = p['raw'] if stamp else _gate(c, 'If', p['raw'], _gate(c, 'Not', _eq(c, p['eligible'], _NONE)))
    _bank(c, p | {'reset': _ZERO}, out, feedback, 'value', _NONE, capture)
    value = out['held_value']
    out['matches'] = _eq(c, value, p['raw'])
    if not stamp:
        out['value'] = _gate(c, 'If', value, p['publish'])
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _packet_publish():
    def publish(c, p):
        n = CornerProgram(c)
        go = n.and_(n.not_(_eq(c, p['eligible'], _NONE)), p['stamp_matches'], *(p[name] for name in _FIELDS))
        return {'publish': go, 'packet_tag': _gate(c, 'If', p['eligible'], go)}
    return _model(('eligible', 'stamp_matches', *_FIELDS), publish)


def _same_target():
    return _model(('target', 'frozen'), lambda c, p: {'same': _eq(c, p['target'], p['frozen']), 'incoming': p['target']})


def _components(max_stages, *, factory_ports=False):
    step = orient(build_step())
    width = max(x for platform in step[0]['BP']['Entries'] for x, _ in footprint(platform)) + 1
    height = max(y for platform in step[0]['BP']['Entries'] for _, y in footprint(platform)) + 1
    count = orient(build_successor(max_stages))
    parts = {'step': (*step, (0, 0)), 'table': (*count, (-1, height + 2))}
    bus = {key: (8+j, 0) for j, key in enumerate(_CLOCKS)} | {'write': (8, 1)}
    for i, name in enumerate(_SLOT_NAMES):
        board, point = step[1]['outputs'][f'next_{name}']
        anchor = step[0]['BP']['Entries'][board]['X'] + point['X'] // 20
        ins: dict[str, tuple[int, int] | Notch] = bus | {
            'candidate': Notch(point['X'] % 20, 2, point['L'], 'N')}
        if not i:
            ins['write'] = Notch(8, 17, 0, 'S')
        outs: dict[str, tuple[int, int] | Notch] = {'value': Notch(9, 17, 1, 'S')}
        model = _memory(slot=i)
        if i:
            outs['empty'] = (9, 1) if i+1 < len(_SLOT_NAMES) else Notch(10, 17, 2, 'S')
        if i > 1:
            ins['prior_empty'] = (9, 1)
        if i+1 < len(_SLOT_NAMES):
            for key, pad in bus.items():
                model.outputs[f'forward_{key}'] = model.inputs[key]
                outs[f'forward_{key}'] = pad
        if i in (0, len(_SLOT_NAMES)-1):
            for j, key in enumerate(_CLOCKS):
                model.outputs[f'counter_{key}'] = model.inputs[key]
                outs[f'counter_{key}'] = (8+j, 0) if i else Notch(8+j, 17, 2, 'S')
        parts[name] = (*_place(model, inputs=ins, outputs=outs, control=True, aligned=True, separate=False),
                       (anchor, height))
    specs = (
        ('clock', _clock(synchronous=factory_ports), 2, (-2, height), False),
        ('phase', _memory(_ZERO, conditional=False), 1, (7, height), True),
        ('flags', _flags(), 2, (width + 1, 1), False),
        ('target_store', _memory(), 1, (8, height), True),
        ('target_input', _same_target(), 1, (8, height + 1), False),
        ('decision', _next_phase(), 2, (width + 1, 2), False),
        ('check', _check(), 1, (width + 3, 2), False),
        ('factory', _factory(), 2, (width + 1, 0), False),
        ('product', _product(), 1, (6, height + 1), False),
        ('length', _memory(_ZERO), 2, (0, height + 1), True),
        ('last', _memory(), 1, (6, height), True),
        ('candidate', _classify(max_stages), 2, (3, height + 1), False),
        ('metadata', _metadata(), 2, (width + 1, 3), False),
        ('virtual_bus', _virtual_bus(), 2, (width + 1, 5), False),
        ('bus', _bus(), 2, (width + 3, 5), False),
        ('eligible', _eligible(), 2, (width + 1, 6), False),
        ('publish', _packet_publish(), 2, (width + 4, 6), False),
        ('stamp', _packet_field(stamp=True), 1, (width + 7, 8), True),
    )
    for name, model, size, pos, state in specs:
        inputs = outputs = None
        if name == 'clock':
            outputs = {key: (8+i, 0) for i, key in enumerate(_CLOCKS)}
        if name == 'last':
            outputs = {'value': (11, 2)}
            for i, key in enumerate(_CLOCKS):
                model.outputs[f'forward_{key}'] = model.inputs[key]
                outputs[f'forward_{key}'] = (8+i, 0)
        if name == 'phase':
            outputs = {'value': (11, 2)}
            for i, key in enumerate(_CLOCKS):
                model.outputs[f'target_{key}'] = model.inputs[key]
                outputs[f'target_{key}'] = (8+i, 0)
        if name == 'target_store':
            outputs = {'value': (11, 2)}
            for i, key in enumerate(_CLOCKS):
                model.outputs[f'packet_{key}'] = model.inputs[key]
                outputs[f'packet_{key}'] = (8+i, 0)
            inputs = {key: (8+i, 0) for i, key in enumerate(_CLOCKS)} | {
                'candidate': Notch(8, 17, 0, 'S'), 'write': Notch(9, 17, 0, 'S')}
        if name == 'virtual_bus':
            outputs = {'address': (9, 0), 'request': (10, 0), 'ack': (11, 0)}
        if name == 'metadata':
            pads = [Notch(x, 17, 0, 'S') for x in range(8, 12)]
            pads.extend(Notch(37, y, 1, 'E') for y in range(11, 7, -1))
            outputs = dict(zip(model.outputs, pads, strict=True))
        if name == 'flags':
            inputs = {'same': Notch(37, 8, 1, 'E')}
            outputs = {'waiting': Notch(8, 2, 0, 'N')}
        if name == 'factory':
            inputs = {'waiting': Notch(8, 17, 0, 'S')}
        if factory_ports and name == 'bus':
            pos = width + 7, 5
            inputs = {key: Notch(37, 8+i, 0, 'E')
                      for i, key in enumerate(('ext_address', 'ext_request', 'ext_ack', 'ext_reset'))}
            outputs = {'bus_address': Notch(2, 8, 0, 'W'), 'bus_request': Notch(8, 2, 0, 'N'),
                       'bus_ack': Notch(28, 2, 0, 'N'), 'bus_run': Notch(28, 17, 0, 'S'),
                       'bus_reset': Notch(2, 9, 0, 'W')}
        if name == 'target_input':
            inputs = {'target': Notch(17, 8, 0, 'E'), 'frozen': (8, 1)}
            outputs = {'same': Notch(17, 9, 0, 'E'), 'incoming': Notch(8, 2, 0, 'N')}
        if name == 'length':
            inputs = {key: Notch(8+i, 2, 2, 'N') for i, key in enumerate(_CLOCKS)} | {'candidate': (8, 1), 'write': (9, 1)}
        parts[name] = (*_place(model, width=size, inputs=inputs, outputs=outputs, control=state, separate=not state and name != 'metadata',
                               aligned=state, front=3), pos)
    packet_bus = {key: (8+i, 0) for i, key in enumerate(_CLOCKS)} | {'eligible': (8, 1), 'publish': (9, 1)}
    for i, name in enumerate(_FIELDS):
        row, col = divmod(i, 3)
        y, side = (17, 'S') if row else (2, 'N')
        model = _packet_field()
        ins = packet_bus | {'raw': Notch(28, y, 1, side)}
        outs: dict[str, tuple[int, int] | Notch] = {'matches': Notch(8, y, 1, side), 'value': Notch(29, y, 1, side)}
        if i == 0:
            outs['value'] = Notch(2, 10, 1, 'W')
        if i == 1:
            outs['value'] = Notch(9, 2, 1, 'N')
        forwarded = packet_bus if col < 2 else {key: packet_bus[key] for key in _CLOCKS} if row else {}
        for signal, pad in forwarded.items():
            model.outputs[f'forward_{signal}'] = model.inputs[signal]
            outs[f'forward_{signal}'] = pad
        parts[f'field_{name}'] = (*_place(model, width=2, inputs=ins, outputs=outs, control=True, separate=False,
                                         aligned=True, front=3), (width + 1 + 2 * col, 7 + row))
    return parts, (-2, -2, width + (12 if factory_ports else 9), height + 8)


def _connections():
    fields = tuple(f'field_{name}' for name in _FIELDS)
    field_begins = fields[::3]
    nets: dict[tuple[str | None, str], list[tuple[str, str]]] = {
        ('clock', key): [(_SLOT_NAMES[0], key)] for key in _CLOCKS}
    nets.update({('last', f'forward_{key}'): [('phase', key)] for key in _CLOCKS})
    nets.update({('target_store', f'packet_{key}'): [(cell, key) for cell in field_begins] for key in _CLOCKS})
    for key in _CLOCKS:
        nets['phase', f'target_{key}'] = [('target_store', key)]
        nets[fields[-1], f'forward_{key}'] = [('stamp', key)]
    for slot, counter in ((_SLOT_NAMES[0], 'length'), (_SLOT_NAMES[-1], 'last')):
        for key in _CLOCKS:
            nets[slot, f'counter_{key}'] = [(counter, key)]
    for before, after in zip(_SLOT_NAMES, _SLOT_NAMES[1:]):
        for signal in (*_CLOCKS, 'write'):
            nets[before, f'forward_{signal}'] = [(after, signal)]
    for first in range(0, len(fields), 3):
        strip = fields[first:first+3]
        for before, after in zip(strip, strip[1:]):
            for signal in (*_CLOCKS, 'eligible', 'publish'):
                nets[before, f'forward_{signal}'] = [(after, signal)]
    nets.update({
        ('phase', 'value'): [('flags', 'phase'), ('decision', 'phase'), ('metadata', 'phase')],
        ('flags', 'boot'): [('target_store', 'write'), ('decision', 'boot')],
        ('flags', 'virtual'): [('candidate', 'virtual'), ('check', 'virtual'), ('virtual_bus', 'virtual'),
                               ('metadata', 'virtual')],
        ('flags', 'waiting'): [('factory', 'waiting')],
        ('flags', 'physical'): [('factory', 'physical'), ('eligible', 'physical'), ('bus', 'physical'),
                                ('metadata', 'physical')],
        ('target_input', 'same'): [('flags', 'same'), ('decision', 'same')],
        ('target_input', 'incoming'): [('target_store', 'candidate')],
        ('target_store', 'value'): [('target_input', 'frozen'), ('product', 'frozen'), ('metadata', 'product')],
        ('decision', 'next'): [('phase', 'candidate')],
        ('check', 'jump'): [('decision', 'checked')],
        ('factory', 'jump'): [('decision', 'factory')],
        ('product', 'product'): [('check', 'product')],
        (_SLOT_NAMES[-1], 'empty'): [('product', 'empty')],
        ('candidate', 'bad'): [('check', 'bad')],
        ('candidate', 'commit'): [(name, 'write') for name in (_SLOT_NAMES[0], 'length', 'last')],
        ('length', 'value'): [('table', 'count'), ('candidate', 'length'),
                              ('virtual_bus', 'length'), ('metadata', 'count'), ('eligible', 'length')],
        ('table', 'increment'): [('length', 'candidate')],
        ('last', 'value'): [('candidate', 'last'), ('virtual_bus', 'last')],
        ('step', 'valid'): [('candidate', 'valid')],
        ('eligible', 'eligible'): [('stamp', 'raw'), ('publish', 'eligible'), *((name, 'eligible') for name in field_begins)],
        ('stamp', 'matches'): [('publish', 'stamp_matches')],
        ('publish', 'publish'): [(name, 'publish') for name in field_begins],
        (None, 'cand_address'): [('eligible', 'cand_address'), ('last', 'candidate'),
                                 ('candidate', 'address'), ('virtual_bus', 'cand_address')],
        (None, 'method_done'): [(name, 'method_done') for name in ('candidate', 'check', 'factory')],
        (None, 'ext_reset'): [(name, 'ext_reset') for name in ('factory', 'eligible', 'bus')],
        ('bus', 'bus_address'): [('eligible', 'ext_address')],
    })
    for key in ('address', 'request', 'ack'):
        nets['virtual_bus', key] = [('bus', key)]
    for name in _SLOT_NAMES:
        nets['step', f'next_{name}'] = [(name, 'candidate')]
        nets[name, 'value'] = [('step', name)]
    nets['slot0', 'value'].append(('product', 'slot0'))
    for before, after in zip(_SLOT_NAMES[1:], _SLOT_NAMES[2:]):
        nets[before, 'empty'] = [(after, 'prior_empty')]
    for field, name in zip(fields, _FIELDS, strict=True):
        nets[None, f'cand_{name}'] = [('step', name), (field, 'raw')]
        nets[field, 'matches'] = [('publish', name)]
    nets[None, 'cand_opcode'].append(('eligible', 'opcode'))
    published = {('phase', 'value'): 'status', ('bus', 'bus_address'): 'bus_address'}
    return nets, published


def _register_observations(bp, report, state):
    """定位每块寄存板的真实 A/B 汇合线，包含实体包的地址签章和六字段。"""
    wiring = Wiring(bp['BP'])
    blocks = (*state, 'stamp', *(f'field_{name}' for name in _FIELDS))
    boards = {board: name for name in blocks for board in report['components'][name]}
    feedback: dict[int, dict[int, set[int]]] = {board: {} for board in boards}
    for net, drivers in wiring.drivers.items():
        if not drivers:
            continue
        board = wiring.entries[drivers[0][0]][0]
        if board not in boards or any(owner != board or _kind(entry) != 'LogicGateIf'
                                     for i, _ in drivers for owner, entry in (wiring.entries[i],)):
            continue
        data = {wiring._find(wiring.pins[i][1][0]) for i, _ in drivers}
        if net in data:
            feedback[board][net] = data - {net}
    labels = {}
    for board, nets in feedback.items():
        pairs = [(a, b) for a, parents in nets.items() for b in parents & nets.keys()]
        if len(pairs) != 1:
            raise ValueError(f'{boards[board]} 未找到唯一的 A/B 回授')
        (a, b), = pairs
        labels[a] = f'{boards[board]}_a'
        labels[b] = f'{boards[board]}_b'
    observe = {}
    for i, (_, _, pins) in wiring.pins.items():
        for pin in pins:
            root = wiring._find(pin)
            name = labels.pop(root, None)
            if name is not None:
                board, entry = wiring.entries[i]
                observe[name] = board, {key: entry.get(key, 0) for key in ('X', 'Y', 'L', 'R')}
        if not labels:
            break
    if labels:
        raise ValueError(f'缺少寄存器观测线 {sorted(labels.values())}')
    return observe


def build(*, leaf_ports=False, factory_ports=False):
    """导出含一份原生组合单步的两遍控制器。"""
    parts, bounds = _components(MAX_STAGES, factory_ports=factory_ports)
    nets, published = _connections()
    # 单步与计数表均保留一次，反馈切边在寄存器的正式输出。
    state = (*_SLOT_NAMES, 'phase', 'length', 'last', 'target_store')
    for name in state:
        ref = parts[name][1]
        ref['observe'] = {'register': ref['outputs']['value']}
    floor_factory = None
    if leaf_ports:
        floor_factory = partial(LeafFloor, faces={'cand_color': 3}, use_jumps=False, prefer_edge=False)
    _qualify_public(parts, nets)
    priority = ((None, 'method_done'), ('target_input', 'same'), ('publish', 'publish'), ('eligible', 'eligible'),
                (None, 'cand_address'), (None, 'cand_opcode'), ('last', 'value'), ('length', 'value'),
                ('table', 'increment'), ('slot0', 'value'), ('product', 'product'), ('check', 'jump'),
                ('step', 'valid'), ('bus', 'bus_address'), ('candidate', 'bad')) + tuple((name, 'value') for name in reversed(_SLOT_NAMES[1:])) + tuple(
        (f'field_{name}', 'matches') for name in reversed(_FIELDS)) + tuple(
        ('target_store', f'packet_{key}') for key in reversed(_CLOCKS))
    bp, report = wire_in_place(parts, nets, published, bounds, blank_cost=1, route_attempts=96,
                               route_first=priority, check_single_input=True, floor_factory=floor_factory)
    for key in _INPUTS:
        if key not in report['inputs']:
            owner = next(name for name, (_, ref, _) in parts.items() if f'{name}_{key}' in ref['inputs'])
            report['inputs'][key] = report['inputs'].pop(f'{owner}_{key}')
    for key in _OUTPUTS:
        if key.startswith('out_'):
            report['outputs'][key] = report['outputs'].pop(f'field_{key[4:]}_value')
        elif key not in report['outputs']:
            owner = next(name for name, (_, ref, _) in parts.items() if f'{name}_{key}' in ref['outputs'])
            report['outputs'][key] = report['outputs'].pop(f'{owner}_{key}')
    bp, report = trim_unused_wires(bp, report)
    if factory_ports:
        report['observe'] = _register_observations(bp, report, state)
    report.update(component='two-pass-verifier-wired', phases=_PHASES, max_stages=MAX_STAGES, virtual_steps=1,
                  clock=_timing(bp, report), feedback_cuts=tuple(report['observe']))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线两遍验收与实体提交主控')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--leaf-ports', action='store_true', help='为板缝合装将候选颜色输入引到开放北边')
    args = parser.parse_args()
    try:
        _write_blueprint(*build(leaf_ports=args.leaf_ports), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
