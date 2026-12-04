"""尾针搜索的外层与子层调度。候选生成和物理像核验由数据通路回报。"""

from enum import IntEnum
from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq, _gate
from .ported_direct_root import _inputs
from .spec_r3_acbc_output import _advance
from .spec_r3_prefix_ring import RING_BANK
from .stream_bus import BusStencil
from .stream_bus_register import snapshot_register_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell


class Request(IntEnum):
    PREFIX = 1
    SOURCE = 2
    IMAGE = 3
    CAP = 4
    CLOSURE = 5
    MEMBER = 6
    SAVE = 7
    RESTORE = 8


class Reply(IntEnum):
    ACCEPT = 1
    REJECT = 2
    EXHAUST = 3


class Branch(IntEnum):
    SINGLE = 0
    DOUBLE = 1
    CHILD = 2


_DONE = 25
_FAILED = 26
_STATE = 'tail_cursor.out_f0'
INPUTS = (*RING_BANK, 'run', 'double', 'reply_phase', 'reply')
OUTPUTS = {'phase': _STATE, 'request': 'tail_request.value', 'depth': 'tail_depth.value',
           'double_page': 'tail_page.value', 'solved': 'tail_solved.value', 'exhausted': 'tail_exhausted.value'}


def phase(branch, request):
    return 8 * branch + request


def transitions():
    """保存后进入子层。子层前缀耗尽时恢复父帧，再推进父成员游标。"""
    rows = []
    for branch in Branch:
        child = branch == Branch.CHILD
        double = branch == Branch.DOUBLE
        p = phase(branch, Request.PREFIX)
        s = phase(branch, Request.SOURCE)
        i = phase(branch, Request.IMAGE)
        c = phase(branch, Request.CAP)
        m = phase(branch, Request.MEMBER)
        l = phase(branch, Request.CLOSURE)
        rows.extend(((p, Reply.ACCEPT, s), (p, Reply.EXHAUST, phase(branch, Request.RESTORE) if child else _FAILED),
                     (s, Reply.ACCEPT, i), (s, Reply.EXHAUST, p), (i, Reply.ACCEPT, c), (i, Reply.REJECT, s),
                     (c, Reply.ACCEPT, m if double else l), (c, Reply.EXHAUST, s)))
        if double:
            save = phase(branch, Request.SAVE)
            rows.extend(((m, Reply.ACCEPT, save), (m, Reply.EXHAUST, c),
                         (save, Reply.ACCEPT, phase(Branch.CHILD, Request.PREFIX))))
        else:
            rows.extend(((l, Reply.ACCEPT, _DONE), (l, Reply.REJECT, c)))
        if child:
            rows.append((phase(branch, Request.RESTORE), Reply.ACCEPT, phase(Branch.DOUBLE, Request.MEMBER)))
    return tuple(rows)


@cache
def _match_reply():
    circuit = Circuit()
    inputs = _inputs(circuit, ('phase', 'reply_phase', 'reply'))
    same = _eq(circuit, inputs['phase'], inputs['reply_phase'])
    return compile_cell(circuit, inputs, {'value': _gate(circuit, 'If', inputs['reply'], same)},
                        size=(8, 7), feedback_safe=True)


@cache
def _reply_select():
    circuit = Circuit()
    inputs = _inputs(circuit, ('reply', 'accept', 'reject', 'exhaust'))
    stencil = BusStencil((5, 6))
    reply = inputs['reply']
    body = stencil.board
    branches = []
    for level, kind in enumerate(Reply):
        name = kind.name.lower()
        data = inputs[name]
        raw = circuit.add('ConstantSignal', config=constant(int(kind)))
        match = _eq(circuit, raw, reply)
        value = _gate(circuit, 'If', data, match)
        branches.append(value)
        for gate, pos, rotation in ((raw, (3, 2, level), 2), (match, (2, 2, level), 1),
                                    (value, (2, 3, level), 0)):
            stencil.gate(circuit, gate.node, pos, rotation)
        stencil.trace(reply, (0, 0, level), (0, 2, level), (1, 2, level))
        body.wire((1, 2, level), reply, 0)
        stencil.pad(name, data, (0, 3, level), 2)
        stencil.trace(data, (0, 3, level), (1, 3, level))
        body.wire((1, 3, level), data, 0)
        body.wire((3, 3, level), 'selected', 2)
        stencil.trace('selected', (3, 3, level), (4, 3, level), (4, 5, level))
        stencil.trace(reply, (0, 0, level), (2, 0, level))
        stencil.trace('selected', (1, 5, level), (4, 5, level))
    for low, x in enumerate((1, 2)):
        stencil.via(x, 1, low, 1)
        stencil.via(x, 4, low, 3)
        for level in (low, low + 1):
            body.wire((x, 0, level), reply, 1)
            body.wire((x, 5, level), 'selected', 3)
    stencil.pad('reply', reply, (0, 0, 0), 2)
    stencil.pad('value', 'selected', (4, 5, 0), 0)
    circuit.aliases.append(tuple(branches))
    return stencil.finish(circuit, inputs, {'value': branches[0]})


@cache
def _initial():
    circuit = Circuit()
    inputs = _inputs(circuit, ('double',))
    one = circuit.add('ConstantSignal', config=constant(phase(Branch.SINGLE, Request.PREFIX)))
    two = circuit.add('ConstantSignal', config=constant(phase(Branch.DOUBLE, Request.PREFIX)))
    return compile_cell(circuit, inputs, {'value': _choose(circuit, inputs['double'], two, one)}, size=(8, 7))


@cache
def _boot():
    circuit = Circuit()
    inputs = _inputs(circuit, ('start', 'initial', 'selected'))
    start = inputs['start']
    return compile_cell(circuit, inputs, {'value': _choose(circuit, start, inputs['initial'], inputs['selected'])},
                        size=(8, 7), feedback_safe=True)


@cache
def _next_controls():
    circuit = Circuit()
    inputs = _inputs(circuit, ('run', 'wanted'))
    n = CornerProgram(circuit)
    empty = circuit.add('ConstantSignal', config=constant(None))
    present = circuit.add('LogicGateCompare', inputs['wanted'], empty, config='Bg==')
    return compile_cell(circuit, inputs, {'keep': n.and_(inputs['run'], n.not_(present)),
                                          'take': n.and_(inputs['run'], present)}, size=(9, 7), feedback_safe=True)


def _table(name, rows, height):
    return Instance(f'tail_{name}', lookup_cell(tuple(rows), size=(5, height), key_pad=(2, 0), result_pad=(2, 0)),
                    {'key': _STATE})


_PIN_INPUTS = ('pin_source', 'pin_target', 'pin_phase', 'pin_ready')


@cache
def _pin_match():
    circuit = Circuit()
    p = _inputs(circuit, ('source', 'target'))
    pinned = circuit.add('VirtualPinPusher', p['source'])
    equal = circuit.add('LogicGateCompare', pinned, p['target'], config='AQ==')
    empty = circuit.add('ConstantSignal', config=constant(None))
    present = circuit.add('LogicGateCompare', p['target'], empty, config='Bg==')
    matched = _gate(circuit, 'And', present, equal)
    choices = tuple(circuit.add('ConstantSignal', config=constant(int(code))) for code in (Reply.ACCEPT, Reply.REJECT))
    return compile_cell(circuit, p, {'verdict': _choose(circuit, matched, *choices)}, size=(12, 11))


@cache
def _verify_offer():
    circuit = Circuit()
    p = _inputs(circuit, ('request', 'reply'))
    closure = _eq(circuit, p['request'], circuit.add('ConstantSignal', config=constant(int(Request.CLOSURE))))
    accepted = _eq(circuit, p['reply'], circuit.add('ConstantSignal', config=constant(int(Reply.ACCEPT))))
    return compile_cell(circuit, p, {'required': _gate(circuit, 'And', closure, accepted)}, size=(8, 7))


@cache
def _tag_reply():
    circuit = Circuit()
    p = _inputs(circuit, ('verdict', 'pin_ready', 'pin_phase', 'reply_phase'))
    confirmed = _gate(circuit, 'And', p['pin_ready'], _eq(circuit, p['pin_phase'], p['reply_phase']))
    return compile_cell(circuit, p, {'value': _gate(circuit, 'If', p['verdict'], confirmed)}, size=(10, 9))


@cache
def _verified_reply():
    circuit = Circuit()
    p = _inputs(circuit, ('required', 'reply', 'checked'))
    reply = _choose(circuit, p['required'], p['checked'], p['reply'])
    return compile_cell(circuit, p, {'value': reply}, size=(8, 8), feedback_safe=True)


def build(*, replay_pin=False):
    """接受同阶段回报。replay_pin 在闭包成功时要求同批候选的原生顶针复演。"""
    rows = transitions()
    live = sorted({src for src, _, _ in rows})
    table_sites = tuple((_table(kind.name.lower(), ((src, dest) for src, reply, dest in rows if reply == kind), 21),
                         0, 2 + 8 * i, 2) for i, kind in enumerate(Reply))
    pin_pages = ((p, 1) for p in live if 8 < p <= 16)
    depth = ((p, int(p > 16)) for p in live)
    match = Instance('tail_match', _match_reply(), {'phase': _STATE, 'reply_phase': 'reply_phase',
                                                    'reply': 'tail_verified.value' if replay_pin else 'reply'})
    select = Instance('tail_pick', _reply_select(), {'reply': 'tail_match.value'} |
                      {kind.name.lower(): f'tail_{kind.name.lower()}.value' for kind in Reply})
    initial = Instance('tail_initial', _initial(), {'double': 'double'})
    boot = Instance('tail_boot', _boot(), {'start': 'tail_start.value', 'initial': 'tail_initial.value', 'selected': 'tail_pick.value'})
    write = Instance('tail_write', _next_controls(), {'run': 'run', 'wanted': 'tail_boot.value'})
    choose = Instance('tail_next', _advance(), {'keep': 'tail_write.keep', 'take': 'tail_write.take',
                                               'current': _STATE, 'following': 'tail_boot.value'})
    bank = Instance('tail_cursor', snapshot_register_cell(1), dict(zip(RING_BANK, RING_BANK, strict=True))
                    | {'f0': 'tail_next.value'})
    places = (*table_sites, (_table('request', ((p, int((p - 1) % 8) + 1) for p in live), 25), 0, 26, 2),
              (_table('page', pin_pages, 12), 0, 34, 2), (_table('depth', depth, 25), 0, 43, 2),
              (_table('solved', ((_DONE, 1),), 6), 0, 34, 17),
              (_table('exhausted', ((_FAILED, 1),), 6), 0, 34, 25),
              (match, 0, 2, 27), (select, 0, 13, 27), (initial, 0, 21, 30), (boot, 0, 12, 36),
              (_table('start', ((None, 1),), 6), 0, 2, 38),
              (write, 0, 22, 40), (choose, 0, 33, 40), (bank, 0, 43, 32))
    inputs, islands = INPUTS, None
    priority = (_STATE, 'tail_next.value', 'tail_match.value')
    if replay_pin:
        check = Instance('tail_pin', _pin_match(), {'source': 'pin_source', 'target': 'pin_target'})
        offer = Instance('tail_verify_offer', _verify_offer(), {'request': OUTPUTS['request'], 'reply': 'reply'})
        tagged = Instance('tail_pin_tag', _tag_reply(), {'verdict': 'tail_pin.verdict'}
                          | {name: name for name in ('pin_ready', 'pin_phase', 'reply_phase')})
        reply = Instance('tail_verified', _verified_reply(), {'required': 'tail_verify_offer.required',
                         'checked': 'tail_pin_tag.value', 'reply': 'reply'})
        inputs = (*inputs, *_PIN_INPUTS)
        islands = (('Foundation_3x3', 0, 0), ('Foundation_2x2', 3, 0))
        places = (*places, (check, 1, 19, 4), (offer, 1, 3, 4), (reply, 1, 9, 16), (tagged, 1, 22, 21))
        priority = ('tail_verified.value', 'tail_pin.verdict', 'tail_verify_offer.required', *priority)
    assembly = assemble_placed(places, inputs=inputs, outputs=OUTPUTS, foundation='Foundation_3x3', backfill=True,
                               islands=islands, route_budget=3000, route_first=priority)
    assembly.report['components'] = {'tail_dispatch': [0]}
    if replay_pin:
        assembly.report['components']['pin_replay'] = [1]
    return assembly
