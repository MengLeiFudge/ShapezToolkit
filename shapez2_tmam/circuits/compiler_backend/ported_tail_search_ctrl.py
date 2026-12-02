"""按八相时钟推进尾部逆推并随阶段写回当前节点。"""

import argparse
from pathlib import Path
from typing import TypedDict

from ...synthesis import tail_search as tail
from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from ._leaf_layout import _wire
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _gate, _lt, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_layout import Notch, _Netlist
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _overlap_controls, _place, _synchronous_overlap, _timing
from .ported_pin_filter import _omit_ports
from .ported_s_counter import _bank
from .ported_tail_frame_store import _qualify_public


_DEPTHS = range(3)
_MAX_DEPTH = _DEPTHS[-1]
_ROWS = range(5)
_BANK_CLOCKS = ('a_keep', 'a_load', 'b_keep', 'b_load')
_ROW_CONTROLS = (*_BANK_CLOCKS, 'take_child', 'take_parent', 'nested')
_PHASES = {name.lower(): value for name, value in vars(tail).items() if name.isupper() and isinstance(value, int)}


class _PlacementProfile(TypedDict, total=False):
    stride: int
    front: int
    aligned: bool
    lanes: tuple[tuple[int, int], ...]
    inputs: dict[str, tuple[int, int] | Notch]
    outputs: dict[str, tuple[int, int] | Notch]


def _is(c, signal, value):
    return _eq(c, signal, Literal(value))


def _transitions(c, phase, rules):
    n = CornerProgram(c)
    return _choice(c, tuple((Literal(dest), n.and_(_is(c, phase, source), *conditions))
                            for source, dest, *conditions in rules))


def _entry():
    def jump(c, p):
        n = CornerProgram(c)
        ready = p['preflight_ready']
        legal = p['preflight_ok']
        can_pin = p['can_pin']
        return {'jump': _transitions(c, p['phase'], (
            (tail.IDLE, tail.PREFLIGHT),
            (tail.PREFLIGHT, tail.S_WAIT, can_pin, ready, legal),
            (tail.PREFLIGHT, tail.CHILD_FAILED, n.or_(n.not_(can_pin), n.and_(ready, n.not_(legal)))),
        ))}
    return _model(('phase', 'preflight_ready', 'preflight_ok', 'can_pin'), jump)


def _stack():
    def jump(c, p):
        n = CornerProgram(c)
        ready = p['s_ready']
        end = p['s_exhausted']
        skip = n.and_(p['resuming'], n.not_(p['s_match']))
        return {'jump': _transitions(c, p['phase'], (
            (tail.S_WAIT, tail.CHILD_FAILED, end),
            (tail.S_WAIT, tail.S_SKIP, ready, n.not_(end), skip),
            (tail.S_WAIT, tail.PIN_WARM, ready, n.not_(end), n.not_(skip)),
            (tail.S_SKIP, tail.S_WAIT, n.not_(ready)),
        ))}
    return _model(('phase', 's_ready', 's_exhausted', 's_match', 'resuming'), jump)


def _pin_offer(*, skip_start=False):
    kind = 'skip_start' if skip_start else 'pin_kind'

    def classify(c, p):
        n = CornerProgram(c)
        member = p[kind] if skip_start else _is(c, p[kind], 2)
        matched = n.and_(p['slots_match'], p['cap_match'])
        resume = _choose(c, matched, Literal(tail.PIN_RESUME), Literal(tail.PIN_SKIP))
        save = _choose(c, member, Literal(tail.SAVE_MEMBER), Literal(tail.SAVE_LEAF))
        found = _choose(c, p['resuming'], resume, save)
        return {'offer': _choose(c, p['pin_exhausted'], Literal(tail.S_SKIP), _gate(c, 'If', found, p['pin_proof']))}
    return _model(('resuming', kind, 'pin_proof', 'pin_exhausted', 'slots_match', 'cap_match'), classify)


def _pin():
    def jump(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        retry = n.or_(_is(c, phase, tail.PIN_SKIP), _is(c, phase, tail.PIN_RESUME))
        waiting = n.or_(_is(c, phase, tail.PIN_WARM), n.and_(retry, n.not_(p['pin_proof'])))
        return {'jump': _choice(c, ((p['offer'], _is(c, phase, tail.PIN_WAIT)),
                                    (Literal(tail.PIN_WAIT), waiting)))}
    return _model(('phase', 'pin_proof', 'offer'), jump)


def _frames():
    def jump(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        has_parent = _lt(c, _ZERO, p['depth'])
        failed = _choose(c, has_parent, Literal(tail.LOAD_PARENT), Literal(tail.EXHAUSTED))
        move = n.or_(_is(c, phase, tail.DESCEND), _is(c, phase, tail.RESTORE))
        return {'jump': _choice(c, (
            (Literal(tail.DESCEND), _is(c, phase, tail.SAVE_MEMBER)),
            (Literal(tail.SOLVED), n.and_(_is(c, phase, tail.SAVE_LEAF), p['leaf_ready'])),
            (Literal(tail.PREFLIGHT), move),
            (failed, _is(c, phase, tail.CHILD_FAILED)),
            (Literal(tail.RESTORE), n.and_(_is(c, phase, tail.LOAD_PARENT), p['frame_valid'])),
        ))}
    return _model(('phase', 'depth', 'frame_valid', 'leaf_ready'), jump)


def _faults(*, skip_start=False):
    kind = 'skip_start' if skip_start else 'pin_kind'

    def check(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        running = n.and_(_lt(c, _ZERO, phase), _lt(c, phase, Literal(tail.SOLVED)))
        member = p[kind] if skip_start else _is(c, p[kind], 2)
        lost = n.and_(p['resuming'], n.or_(p['s_exhausted'], p['pin_exhausted'],
                                         n.and_(p['pin_proof'], n.not_(member))))
        invalid = n.or_(p['support_fault'], p['pin_fault'], n.and_(p['s_ready'], p['s_exhausted']),
                        n.and_(p['pin_proof'], p['pin_exhausted']), lost)
        return {'fault': n.or_(p['invalid_state'], n.and_(running, invalid))}
    return _model(('phase', 'resuming', 'support_fault', 's_ready', 's_exhausted', 'pin_proof',
                   'pin_exhausted', 'pin_fault', kind, 'invalid_state'), check)


def _limits():
    def check(c, p):
        n = CornerProgram(c)
        phase, depth = p['phase'], p['depth']
        bad_phase = n.or_(_lt(c, phase, _ZERO), _lt(c, Literal(tail.FAULT), phase))
        no_slot = n.and_(_is(c, depth, _MAX_DEPTH),
                         n.or_(_is(c, phase, tail.SOLVED),
                               n.and_(_lt(c, Literal(tail.S_WAIT - 1), phase),
                                      _lt(c, phase, Literal(tail.LOAD_PARENT)))))
        no_parent = n.and_(_is(c, depth, 0), n.or_(_is(c, phase, tail.LOAD_PARENT), _is(c, phase, tail.RESTORE)))
        return {'invalid_state': n.or_(p['bad_bounds'], bad_phase, no_slot, no_parent)}
    return _model(('phase', 'depth', 'bad_bounds'), check)


def _next():
    jumps = ('entry', 'stack', 'pin', 'frames')

    def choose(c, p):
        n = CornerProgram(c)
        vacant = tuple(_eq(c, p[name], _NONE) for name in jumps)
        run = n.not_(p['fault'])
        moves = tuple((p[name], n.and_(run, n.not_(empty))) for name, empty in zip(jumps, vacant, strict=True))
        return {'next': _choice(c, (*moves, (p['phase'], n.and_(run, *vacant)), (Literal(tail.FAULT), p['fault'])))}
    return _model(('phase', 'fault', *jumps), choose)


def _actions():
    def choose(c, p):
        n = CornerProgram(c)
        phase, target = p['phase'], p['next']
        begin = _is(c, target, tail.PREFLIGHT)
        return {'take_child': n.and_(begin, _is(c, phase, tail.DESCEND)),
                'take_parent': n.and_(begin, _is(c, phase, tail.RESTORE)),
                'clear_resume': n.and_(_is(c, phase, tail.PIN_RESUME), _is(c, target, tail.PIN_WAIT))}
    return _model(('phase', 'next'), choose)


def _state(c, p, out, feedback, field, value):
    _bank(c, p | {'reset': _ZERO}, out, feedback, field, _NONE, value)


def _phase_register():
    c = Circuit()
    p = _inputs(c, (*_BANK_CLOCKS, 'next', 'a_phase', 'b_phase'))
    out, feedback = {}, {}
    _state(c, p, out, feedback, 'phase', p['next'])
    held = out['held_phase']
    out['phase'] = _choose(c, _eq(c, held, _NONE), _ZERO, held)
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _depth_update():
    def choose(c, p):
        n = CornerProgram(c)
        depth = p['depth']
        down, up = p['take_child'], p['take_parent']
        choices = [(depth, n.not_(n.or_(down, up)))]
        for d in _DEPTHS[1:]:
            raise_depth = n.and_(_is(c, depth, d - 1), down)
            lower_depth = n.and_(_is(c, depth, d), up)
            choices.append((Literal(d), raise_depth))
            choices.append((Literal(d - 1), lower_depth))
        return {'next_depth': _choice(c, choices)}
    return _model(('depth', 'take_child', 'take_parent'), choose)


def _depth_register():
    c = Circuit()
    p = _inputs(c, (*_BANK_CLOCKS, 'next_depth', 'a_depth', 'b_depth'))
    out, feedback = {}, {}
    _state(c, p, out, feedback, 'depth', p['next_depth'])
    held = out['held_depth']
    out['depth'] = _choose(c, _eq(c, held, _NONE), _ZERO, held)
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _resume_register():
    c = Circuit()
    p = _inputs(c, (*_BANK_CLOCKS, 'take_parent', 'clear_resume', 'a_resume', 'b_resume'))
    n = CornerProgram(c)
    held = _is(c, p['a_resume'], 1)
    value = n.or_(p['take_parent'], n.and_(held, n.not_(p['clear_resume'])))
    out, feedback = {'resuming': held}, {}
    _state(c, p, out, feedback, 'resume', value)
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _node_row(*, forward):
    c = Circuit()
    p = _inputs(c, (*_BANK_CLOCKS, 'take_child', 'take_parent', 'nested', 'root', 'child', 'parent',
                    'a_row', 'b_row'))
    n = CornerProgram(c)
    keep = n.not_(n.or_(p['take_child'], p['take_parent']))
    value = _choice(c, ((p['child'], p['take_child']), (p['parent'], p['take_parent']), (p['a_row'], keep)))
    out, feedback = {}, {}
    _state(c, p, out, feedback, 'row', value)
    out['node'] = _choose(c, p['nested'], out['held_row'], p['root'])
    model = _Netlist.from_circuit(c, p, out, feedback=feedback)
    if forward:
        model.outputs.update({f'forward_{name}': model.inputs[name] for name in _ROW_CONTROLS})
    return model


def _budget():
    def decode(c, p):
        n = CornerProgram(c)
        depth, budget = p['depth'], p['budget']
        nested = _lt(c, _ZERO, depth)
        in_range = tuple(n.or_(*(_is(c, value, d) for d in _DEPTHS)) for value in (depth, budget))
        valid = n.and_(*in_range, n.not_(_lt(c, budget, depth)))
        available = n.and_(valid, _lt(c, depth, budget))
        one_left = n.and_(_is(c, depth, 0), _is(c, budget, _MAX_DEPTH))
        return {'nested': nested, 'can_pin': n.and_(available, p['node_eligible']),
                'remaining_pins': one_left, 'bad_bounds': n.not_(valid)}
    return _model(('depth', 'budget', 'node_eligible'), decode)


def _start_flags():
    def emit(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        solved = _is(c, phase, tail.SOLVED)
        until_down = _lt(c, phase, Literal(tail.LOAD_PARENT))
        running = {name: n.or_(solved, n.and_(_lt(c, Literal(first - 1), phase), until_down))
                   for name, first in (('s_enable', tail.S_WAIT), ('pin_enable', tail.PIN_WAIT))}
        running.update(preflight=_is(c, phase, tail.PREFLIGHT), s_advance=_is(c, phase, tail.S_SKIP),
                       proof_missed=n.or_(_is(c, phase, tail.PIN_SKIP), _is(c, phase, tail.PIN_RESUME)))
        return {name: n.and_(p['enable'], value) for name, value in running.items()}
    return _model(('enable', 'phase'), emit)


def _frame_flags(*, terminal=False):
    def emit(c, p):
        n = CornerProgram(c)
        phase, enabled = p['phase'], p['enable']
        leaves = ({'solved': tail.SOLVED, 'exhausted': tail.EXHAUSTED, 'fault': tail.FAULT} if terminal else
                  {'capture_leaf': tail.SAVE_LEAF, 'down': tail.DESCEND, 'restore': tail.RESTORE,
                   'resumed': tail.PIN_RESUME})
        out = {name: n.and_(enabled, _is(c, phase, index)) for name, index in leaves.items()}
        if not terminal:
            out['save'] = n.or_(out['capture_leaf'], n.and_(enabled, _is(c, phase, tail.SAVE_MEMBER)))
            out['read_parent'] = n.or_(out['restore'], n.and_(enabled, _is(c, phase, tail.LOAD_PARENT)))
        return out
    return _model(('enable', 'phase'), emit)


def _frame_addresses():
    def address(c, p):
        depth = p['depth']
        previous = _choice(c, tuple((Literal(d - 1), _is(c, depth, d)) for d in _DEPTHS[1:]))
        cursor = _choose(c, p['resuming'], depth, _NONE)
        read = _choose(c, p['read_parent'], previous, cursor)
        return {'read_depth': _choose(c, p['solved'], p['replay_read'], read)}
    return _model(('depth', 'resuming', 'read_parent', 'solved', 'replay_read'), address)


def _frame_outputs():
    def controls(c, p):
        n = CornerProgram(c)
        depth, solved = p['depth'], p['solved']
        active = n.and_(solved, _lt(c, depth, Literal(_MAX_DEPTH)))
        count = tuple((Literal(d + 1), n.and_(active, _is(c, depth, d))) for d in _DEPTHS[:-1])
        return {'write_depth': depth, 'capture': n.and_(p['save'], _lt(c, depth, Literal(_MAX_DEPTH))),
                'frame_enable': n.and_(p['enable'], p['frame_hold']),
                'frame_count': _choice(c, (*count, (_ZERO, n.not_(active))))}
    return _model(('depth', 'solved', 'save', 'enable', 'frame_hold'), controls)


def _forward(model, names):
    model.outputs.update({f'forward_{name}': model.inputs[name] for name in names})
    return model


def _components(*, synchronous=False, split_edges=False):
    clock = _synchronous_overlap if synchronous else _overlap_controls
    kind = 'skip_start' if split_edges else 'pin_kind'
    specs = (
        ('phases', _model((*_BITS, 'enable'), clock), (0, 7), 2),
        ('phase', _forward(_phase_register(), _BANK_CLOCKS), (2, 7), 1),
        ('depth', _forward(_depth_register(), _BANK_CLOCKS), (3, 7), 1),
        ('resume', _forward(_resume_register(), _BANK_CLOCKS), (4, 7), 1),
        ('next', _next(), (6, 2), 2),
        ('entry', _entry(), (0, 0), 1), ('stack', _stack(), (1, 0), 2), ('pin', _pin(), (3, 0), 1),
        ('offer', _pin_offer(skip_start=split_edges), (4, 0), 2),
        ('faults', _faults(skip_start=split_edges), (6, 0), 2), ('frames', _frames(), (8, 0), 2),
        ('limits', _limits(), (6, 1), 2),
        ('actions', _actions(), (9, 3), 1), ('depth_update', _depth_update(), (4, 3), 2),
        ('budget', _budget(), (0, 2), 2), ('calls', _start_flags(), (0, 5), 2),
        ('flags', _frame_flags(), (2, 5), 2), ('terminal', _frame_flags(terminal=True), (8, 5), 1),
        ('address', _frame_addresses(), (8, 4), 2), ('write', _frame_outputs(), (6, 3), 2),
    )
    parts = {}
    for name, model, pos, width in specs:
        profile: _PlacementProfile = {'stride': 2, 'front': 3}
        bank_ports: dict[str, tuple[int, int] | Notch] = {key: (8+i, 0) for i, key in enumerate(_BANK_CLOCKS)}
        if name == 'phases':
            profile['outputs'] = bank_ports
            if synchronous:
                profile['inputs'] = {name: (8 + i, 0) for i, name in enumerate(_BITS)} | {
                    'enable': Notch(8, 2, 0, 'N')}
                profile.update(stride=2, front=2)
        if name in ('phase', 'depth', 'resume'):
            extra = tuple(key for key in model.inputs if key not in bank_ports)
            value = next(iter(model.outputs))
            profile['inputs'] = bank_ports | {key: Notch(8+i, 2, 0, 'N') for i, key in enumerate(extra)}
            profile['outputs'] = {value: Notch(11, 2, 0, 'N')} | {
                f'forward_{key}': port for key, port in bank_ports.items()}
        if name == 'next':
            profile['inputs'] = {'phase': (8, 0), 'entry': Notch(8, 2, 0, 'N'),
                                 'stack': Notch(9, 2, 1, 'N'), 'pin': Notch(10, 2, 2, 'N'),
                                 'frames': Notch(28, 2, 0, 'N'), 'fault': Notch(29, 2, 1, 'N')}
        if name == 'actions':
            profile['inputs'] = {'phase': Notch(8, 2, 0, 'N'), 'next': Notch(9, 2, 0, 'N')}
        if name == 'stack':
            profile.update(aligned=True, stride=3)
        if name in ('faults', 'depth_update', 'resume', 'budget', 'address', 'write'):
            profile.update(aligned=True)
        top_inputs = {
            'entry': ('preflight_ready', 'preflight_ok'),
            'stack': ('s_ready', 's_exhausted', 's_match'),
            'pin': ('pin_proof',),
            'offer': ('pin_proof', 'pin_exhausted', kind, 'slots_match', 'cap_match'),
            'faults': ('pin_proof', 'pin_exhausted', kind, 's_ready', 's_exhausted'),
        }
        if name in top_inputs:
            inputs: dict[str, tuple[int, int] | Notch] = {
                key: (8+i%4, i//4) for i, key in enumerate(model.inputs)}
            pin_layers = {'pin_proof': 0, 'pin_exhausted': 1, kind: 2}
            inputs.update({key: Notch(8+i%4+20*(i//4), 2, pin_layers.get(key, 0), 'N')
                           for i, key in enumerate(top_inputs[name])})
            if name == 'pin':
                inputs['offer'] = Notch(17, 11, 2, 'E')
                profile['outputs'] = {'jump': Notch(8, 17, 1, 'S')}
            if name == 'offer':
                profile['outputs'] = {'offer': Notch(2, 11, 2, 'W')}
            if name == 'faults':
                inputs.update(pin_fault=Notch(29, 2, 1, 'N'), support_fault=Notch(28, 2, 2, 'N'))
                inputs['invalid_state'] = Notch(9, 17, 1, 'S')
                profile['outputs'] = {'fault': Notch(28, 17, 1, 'S')}
            profile['inputs'] = inputs
        if name == 'limits':
            profile['outputs'] = {'invalid_state': Notch(9, 2, 1, 'N')}
        if name == 'calls':
            profile['outputs'] = {key: Notch(28+i%4, 17, i//4, 'S')
                                  for i, key in enumerate(model.outputs)}
        if name == 'terminal':
            profile['outputs'] = {'solved': (11, 2), 'exhausted': Notch(8, 17, 0, 'S'),
                                  'fault': Notch(9, 17, 0, 'S')}
        if name == 'budget':
            profile['inputs'] = {'depth': (8, 0), 'budget': Notch(8, 17, 0, 'S'),
                                 'node_eligible': Notch(9, 17, 0, 'S')}
        if name == 'write':
            profile['inputs'] = {'depth': (8, 0), 'solved': (9, 0), 'enable': (11, 0),
                                 'save': Notch(8, 17, 0, 'S'), 'frame_hold': Notch(28, 17, 0, 'S')}
        if name == 'frames':
            profile.update(stride=1, aligned=True, lanes=((3, 0), (6, 0), (9, 1), (13, 2)))
            profile['inputs'] = {'phase': Notch(8, 2, 0, 'N'), 'leaf_ready': Notch(28, 2, 0, 'N'),
                                 'frame_valid': Notch(28, 17, 0, 'S'), 'depth': (8, 0)}
        split_clock = synchronous and name == 'phases'
        if split_edges and name == 'write':
            pos = (8, 9)
        parts[name] = (*_place(model, width=width, control=not split_clock, separate=split_clock, **profile), pos)
    names = ('root', 'child')
    ins: dict[str, tuple[int, int] | Notch] = dict(zip(_ROW_CONTROLS, ((8, 0), (9, 0), (10, 0), (11, 0),
               (8, 1), (9, 1), (10, 1)), strict=True))
    ins.update({name: Notch(8+i, 2, 0, 'N') for i, name in enumerate(names)})
    ins['parent'] = Notch(9, 17, 1, 'S')
    if split_edges:
        # 旋转后子行与当前行同朝东，父行回到存储一侧。
        ins['child'] = Notch(10, 17, 2, 'S')
        ins['parent'] = Notch(11, 2, 1, 'N')
    outs = {'node': Notch(8, 17, 1, 'S')}
    forwards = {f'forward_{name}': site for name, site in ins.items() if name in _ROW_CONTROLS}
    rows = tuple(_place(_node_row(forward=forward), width=1, inputs=ins,
                        outputs=outs | (forwards if forward else {}), control=True,
                        separate=False, stride=2, front=3) for forward in (True, False))
    first_ins = ins | {name: Notch(8+i, 2, 1, 'N') for i, name in enumerate(_ROW_CONTROLS[4:])}
    first = _place(_node_row(forward=True), width=1, inputs=first_ins, outputs=outs | forwards,
                   control=True, separate=False, stride=2, front=3)
    for z in _ROWS:
        position = (13, 8 - z) if split_edges else (5 + z, 7)
        parts[f'row{z}'] = (*orient(first if z == 0 else rows[z == 4], 3 if split_edges else 0), position)
    return parts


def _connections(parts, *, split_edges=False):
    nets = {}
    published = {}

    def connect(start, targets, public=None):
        nets[start] = targets
        if public is not None:
            published[start] = public

    def receivers(name):
        return [(part, name) for part, (_, report, _) in parts.items()
                if name in report['inputs'] and (part not in ('row1', 'row2', 'row3', 'row4')
                                                 or name not in _ROW_CONTROLS)]

    kind = 'skip_start' if split_edges else 'pin_kind'
    for name in ('enable', *_BITS, 's_ready', 's_exhausted', 'pin_proof', 'pin_exhausted', kind):
        connect((None, name), receivers(name))
    for name in ('phase', 'depth', 'resuming', 'take_parent', 'take_child', 'clear_resume', 'can_pin', 'nested',
                 'next', 'next_depth', 'read_parent', 'solved', 'save', 'offer', 'bad_bounds', 'invalid_state'):
        sources = [part for part, (_, report, _) in parts.items() if name in report['outputs']]
        part, = sources
        public = name if name in ('phase', 'depth', 'read_parent', 'solved', 'save') else None
        connect((part, name), receivers(name), public)
    for name in ('entry', 'stack', 'pin', 'frames', 'faults'):
        connect((name, 'jump' if name != 'faults' else 'fault'), [('next', name if name != 'faults' else 'fault')])
    chain = ('phases', 'phase', 'depth', 'resume', 'row0')
    for before, after in zip(chain, chain[1:]):
        for name in _BANK_CLOCKS:
            connect((before, name if before == 'phases' else f'forward_{name}'), [(after, name)])
    for z in range(4):
        for name in _ROW_CONTROLS:
            connect((f'row{z}', f'forward_{name}'), [(f'row{z+1}', name)])
    for part, name in (('phase', 'phase'), ('depth', 'depth'), ('resume', 'resuming'), *((f'row{z}', 'node') for z in _ROWS)):
        report = parts[part][1]
        report['observe'] = {'register': report['outputs'][name]}
    return nets, published


def build(*, synchronous=False, split_edges=False):
    """生成尾部调度、帧地址与当前节点的有线控制。"""
    parts = _components(synchronous=synchronous, split_edges=split_edges)
    nets, published = _connections(parts, split_edges=split_edges)
    if split_edges:
        flags, ports, _ = parts['flags']
        _omit_ports(flags, ports['outputs'], ('down', 'restore', 'resumed'))
    _qualify_public(parts, nets)
    if split_edges:
        first = (('budget', 'nested'), ('actions', 'take_child'), ('actions', 'take_parent'))
        bp, report = _wire(parts, nets, published, (-7, -3, 17, 13), None,
                           blank_cost=1, route_attempts=72, retries=8, priority=first)
    else:
        bp, report = wire_in_place(parts, nets, published, (-7, -3, 13, 11), blank_cost=1, route_attempts=96,
                                   check_single_input=True)
    for part, names in (('entry', ('preflight_ready', 'preflight_ok')), ('stack', ('s_match',)),
                        ('offer', ('slots_match', 'cap_match')), ('frames', ('frame_valid', 'leaf_ready')),
                        ('budget', ('budget', 'node_eligible')), ('faults', ('pin_fault', 'support_fault')),
                        ('address', ('replay_read',)), ('write', ('frame_hold',))):
        for name in names:
            report['inputs'][name] = report['inputs'].pop(f'{part}_{name}')
    for z in _ROWS:
        prefix = f'row{z}'
        for name, public in (('root', f'root_row{z}'), ('child', f'child_row{z}'), ('parent', f'parent_target{z}')):
            report['inputs'][public] = report['inputs'].pop(f'{prefix}_{name}')
        report['outputs'][f'node_row{z}'] = report['outputs'].pop(f'{prefix}_node')
    for part in ('calls', 'flags', 'terminal', 'address', 'write', 'budget'):
        for name in tuple(report['outputs']):
            if name.startswith(f'{part}_'):
                report['outputs'][name.removeprefix(f'{part}_')] = report['outputs'].pop(name)
    bp, report = trim_unused_wires(bp, report)
    report.update(component='tail-search-ctrl-wired', phases=_PHASES, max_depth=_MAX_DEPTH,
                  max_pin_budget=_MAX_DEPTH, clock=_timing(bp, report), feedback_cuts=tuple(report['observe']))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出统一有线尾部搜索控制器')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
