"""四列候选、模板闭包、制造证书和正向顶针之间的有线控制。"""

import argparse
from enum import IntEnum
from pathlib import Path

from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_assembly import _wire_corridor
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _lt, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import wire_in_place
from .ported_kg_support import _board
from .ported_layout import Notch, _Netlist
from .ported_pin_control import _hold, _idle, _is, _jump
from .ported_pin_enum import _NONE, _ZERO, _choice, _overlap_controls, _place, _timing
from .ported_s_counter import _bank


class Phase(IntEnum):
    TUPLE = 0
    PLAN = 1
    CLEAR = 2
    CLOSURE = 3
    PROOF = 4
    REPLAY = 5
    TEMPLATE_MISSED = 6
    MEMBER_MISSED = 7
    ACCEPTED = 8
    ADVANCE = 9
    EXHAUSTED = 10
    FAULT = 11


_P = Phase
_PARAMETERS = ('mask', *(f'member{q}' for q in range(4)))
_BUS = {'phase': (8, 1), 'jump': (9, 1), 'template': (10, 1), 'frozen': (11, 1), 'clear': (8, 2)}


def _state(*, resume=False):
    c = Circuit()
    p = _inputs(c, (*_BITS, 'enable', 'data_phase', 'a_phase', 'b_phase'))
    out, feedback = {}, {}
    clock = p | {'enable': p['armed']} if resume else p
    update = c.add('LogicGateIf', p['data_phase'], p['enable']) if resume else p['data_phase']
    _bank(c, p | _overlap_controls(c, clock) | {'reset': _ZERO}, out, feedback, 'phase', _NONE, update)
    out.update(phase=out['held_phase'], publish=out['held_phase'])
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _tuple():
    def choose(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        frozen = _is(c, p['tuple_ready'], 1)
        exhausted = _is(c, p['tuple_exhausted'], 1)
        offer = _is(c, p['plan_ready'], 1)
        template = _is(c, p['kind'], 1)
        launch = n.or_(template, _is(c, p['kind'], 2))
        end = _is(c, p['kind'], 0)
        absent = n.not_(offer)
        waiting = _idle(c, phase)
        offer = n.and_(_is(c, phase, _P.PLAN), offer)
        retry = n.or_(_is(c, phase, _P.TEMPLATE_MISSED), _is(c, phase, _P.MEMBER_MISSED))
        request = n.and_(absent, n.or_(retry, n.and_(waiting, frozen, n.not_(exhausted))))
        jump = _choice(c, ((Literal(int(_P.PLAN)), request),
                           (Literal(int(_P.EXHAUSTED)), n.and_(waiting, exhausted)),
                           (Literal(int(_P.CLEAR)), n.and_(offer, launch)),
                           (Literal(int(_P.ADVANCE)), n.and_(offer, end)),
                           (Literal(int(_P.FAULT)), n.and_(offer, n.not_(n.or_(launch, end)))),
                           (_ZERO, n.and_(_is(c, phase, _P.ADVANCE), n.not_(frozen)))))
        return dict(phase=phase, jump=jump, template=template, frozen=frozen)
    return _model(('phase', 'tuple_ready', 'tuple_exhausted', 'plan_ready', 'kind'), choose)


def _responses(proof):
    stage = 'proof' if proof else 'replay'
    shared = ('phase', 'jump', 'template', 'frozen')

    def choose(c, p):
        n = CornerProgram(c)
        idle = _idle(c, p[f'{stage}_done'])
        done = _is(c, p[f'{stage}_done'], 1)
        ok = n.and_(done, _is(c, p[f'{stage}_ok'], 1))
        if proof:
            missed = n.and_(done, _is(c, p['proof_ok'], 0), n.not_(p['template']))
            rules = ((_P.PROOF, _P.REPLAY, ok), (_P.PROOF, _P.MEMBER_MISSED, missed),
                     (_P.PROOF, _P.FAULT, n.not_(n.or_(idle, ok, missed))))
        else:
            rules = ((_P.REPLAY, _P.ACCEPTED, ok), (_P.REPLAY, _P.FAULT, n.not_(n.or_(idle, ok))))
        jump = _jump(c, p['phase'], rules, p['jump'])
        return {name: p[name] for name in shared if name != 'jump'} | {
            'jump': jump, 'clear': idle if proof else n.and_(idle, p['clear'])}
    return _model((*shared, f'{stage}_done', f'{stage}_ok') + (() if proof else ('clear',)), choose)


def _closure():
    def choose(c, p):
        n = CornerProgram(c)
        clear = n.and_(p['clear'], _idle(c, p['closure_chosen']), _idle(c, p['closure_exhausted']))
        missed = _is(c, p['closure_exhausted'], 1)
        success = n.and_(_is(c, p['closure_chosen'], 1), n.not_(missed))
        jump = _jump(c, p['phase'], (
            (_P.CLEAR, _P.CLOSURE, clear, p['template']),
            (_P.CLEAR, _P.PROOF, clear, n.not_(p['template'])),
            (_P.CLOSURE, _P.PROOF, success), (_P.CLOSURE, _P.TEMPLATE_MISSED, missed),
        ), p['jump'])
        return {'phase': p['phase'], 'jump': jump, 'frozen': p['frozen']}
    return _model(('phase', 'jump', 'template', 'frozen', 'clear', 'closure_chosen', 'closure_exhausted'), choose)


def _finish(*, resume=False):
    def choose(c, p):
        n = CornerProgram(c)
        state = p['phase']
        protected = n.and_(_lt(c, _ZERO, state), _lt(c, state, Literal(int(_P.ADVANCE))))
        lost = n.and_(protected, n.not_(p['frozen']))
        jump = p['jump']
        if resume:
            retry = n.and_(_is(c, state, _P.ACCEPTED), _is(c, p['kind'], 2), p['proof_missed'])
            # 已冻结的成员走与普通证书穷尽相同的 reject=2 握手。
            jump = _choose(c, retry, Literal(int(_P.MEMBER_MISSED)), jump)
        return {'next': _choose(c, lost, Literal(int(_P.FAULT)), _hold(c, state, jump))}
    fields = ('phase', 'jump', 'frozen')
    return _model((*fields, 'kind', 'proof_missed') if resume else fields, choose)


def _publish(calls):
    def emit(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        accepted = _is(c, phase, _P.ACCEPTED)
        if not calls:
            return dict(reject=_choice(c, ((Literal(1), _is(c, phase, _P.TEMPLATE_MISSED)),
                                           (Literal(2), _is(c, phase, _P.MEMBER_MISSED)))), accepted=accepted,
                        tuple_advance=_is(c, phase, _P.ADVANCE), exhausted=_is(c, phase, _P.EXHAUSTED),
                        fault=_is(c, phase, _P.FAULT))
        replay = n.or_(accepted, _is(c, phase, _P.REPLAY))
        proof = n.or_(replay, _is(c, phase, _P.PROOF))
        solve = n.or_(proof, _is(c, phase, _P.CLOSURE))
        plan = n.or_(solve, _is(c, phase, _P.PLAN), _is(c, phase, _P.CLEAR))
        template = _is(c, p['mode_kind'], 1)
        return dict(plan=plan, mode=n.and_(plan, template), skip_start=n.and_(proof, _is(c, p['mode_kind'], 2)),
                    closure_start=n.and_(solve, template), proof=proof, replay=replay, phase=phase)
    return _model(('phase', 'mode_kind') if calls else ('phase',), emit)


def _edge(names, side, *, offset=0):
    y = 2 if side == 'N' else 17
    return {name: Notch(8 + (i + offset) % 4 + 20 * ((i + offset) // 12), y, (i + offset) // 4 % 3, side)
            for i, name in enumerate(names)}


def _components(*, resume=False):
    def place(model, coords, width, inputs, outputs=None, **profile):
        return (*_place(model, width=width, control=True, inputs=inputs, outputs=outputs, **profile), coords)

    inputs = dict(zip((*_BITS, 'enable'), ((8, 0), (9, 0), (10, 0), (11, 0), (8, 1)), strict=True))
    inputs |= _edge(('data_phase',), 'S', offset=12)
    outputs = {'phase': _BUS['phase']} | _edge(('publish',), 'S', offset=13)
    parts = {'state': place(_state(resume=resume), (0, 0), 2, inputs, outputs, separate=False, stride=3, front=5)}
    tuples = _tuple()
    tuples.outputs['mode_kind'] = tuples.inputs['kind']
    parts['tuple'] = place(tuples, (2, 0), 2, {'phase': _BUS['phase']} | _edge(
        ('tuple_ready', 'tuple_exhausted', 'plan_ready', 'kind'), 'N'),
        {n: _BUS[n] for n in tuples.outputs if n in _BUS} | _edge(('mode_kind',), 'S'),
        separate=False, stride=3, front=5)
    for q, name in enumerate(('proof', 'replay')):
        model = _responses(not q)
        inputs = {n: _BUS[n] for n in model.inputs if n in _BUS} | _edge((f'{name}_done', f'{name}_ok'), 'N')
        parts[name] = place(model, (4 + q * 2, 0), 2, inputs, _BUS, separate=False, front=5)
    body = _closure()
    parts['closure'] = place(body, (8, 0), 2, _BUS | _edge(('closure_chosen', 'closure_exhausted'), 'N'),
                             {name: _BUS[name] for name in body.outputs}, separate=False, front=5)
    finish_inputs = {n: _BUS[n] for n in ('phase', 'jump', 'frozen')}
    if resume:
        finish_inputs |= _edge(('kind', 'proof_missed'), 'N')
    parts['finish'] = place(_finish(resume=resume), (10, 0), 1, finish_inputs, _edge(('next',), 'S'))
    emit = _publish(True)
    outputs = _edge(tuple(emit.outputs)[:6], 'S') | {'phase': (8, 0)}
    publish_y = 2 if resume else 1
    parts['publish'] = place(emit, (2, publish_y), 2, {'phase': (8, 0), **_edge(('mode_kind',), 'N')}, outputs,
                             separate=False, front=5)
    status = _publish(False)
    parts['status'] = place(status, (4, publish_y), 1, {'phase': (8, 0)}, _edge(tuple(status.outputs), 'S'))
    pins_in = _edge(_PARAMETERS, 'S')
    pins_out = {name: Notch(17, 8 + i % 4, i // 4, 'E') for i, name in enumerate(_PARAMETERS)}
    parts['parameters'] = (*_board(*_wire_corridor('Foundation_1x1', {n: n for n in _PARAMETERS}, pins_in, pins_out)), (5, 1))
    return parts


def build(*, resume=False):
    """生成单次顶针层控制器。整厂版可拒绝已接收的成员并续查。"""
    parts = _components(resume=resume)
    parts['state'][1]['observe'] = {'phase': parts['state'][1]['outputs']['phase']}
    if resume:
        parts['state'][1]['observe']['publish'] = parts['state'][1]['outputs']['publish']
    nets = {}
    for a, b in (('state', 'tuple'), ('tuple', 'proof'), ('proof', 'replay'), ('replay', 'closure'), ('closure', 'finish')):
        for n in parts[b][1]['inputs']:
            if n in parts[a][1]['outputs']:
                nets[a, n] = [(b, n)]
    nets.update({('finish', 'next'): [('state', 'data_phase')],
                 ('state', 'publish'): [('publish', 'phase')], ('tuple', 'mode_kind'): [('publish', 'mode_kind')],
                 ('publish', 'phase'): [('status', 'phase')]})
    if resume:
        nets['tuple', 'mode_kind'].append(('finish', 'kind'))
    bounds = (-2, -2, 13, 5) if resume else (-1, -1, 12, 3)
    priority = (('finish', 'next'),) if resume else ()
    bp, report = wire_in_place(parts, nets, {}, bounds, blank_cost=3, route_first=priority)
    report.update(component='pin-layer-ctrl-wired', clock=_timing(bp, report))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成有线单次顶针层搜索控制器')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--resume', action='store_true', help='接入整厂 proof_missed 回溯口')
    args = parser.parse_args()
    try:
        _write_blueprint(*build(resume=args.resume), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
