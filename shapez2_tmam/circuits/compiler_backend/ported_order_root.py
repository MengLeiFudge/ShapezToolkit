"""把订单资格、根搜索和全厂状态接成共用八相时钟的控制器。"""

import argparse
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Circuit, Literal, Ref
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_layout import Notch, _Netlist
from .ported_pin_enum import _NONE, _ZERO, _choice, _overlap_controls, _place, _timing
from .ported_s_counter import _bank
from .ported_tail_frame_store import _qualify_public

_PHASES = dict(idle=0, order=1, closure=2, snapshot=3, unknown=4, invalid=5, tail=6, fault=7, replay=8)
_CU = Literal(Rules().parse('cu------'))
_FACTS = {'nonempty': (8, 0), 'unknown': (9, 0), 'high_crystal': (10, 0),
          'bottom_crystal': (11, 0), 'low_crystal': (11, 1)}
_STROBES = ('a_load', 'a_keep', 'b_load', 'b_keep')


def _order_row(z, *, first):
    facts = () if z == 0 else ('nonempty', 'unknown', 'bottom_crystal')
    if z >= 2:
        facts += ('low_crystal',)
    if z >= 3:
        facts += ('high_crystal',)
    shared = ('left_unknown', 'left_crystal')
    names = ('row', *facts) if first else ('row', *facts, *shared)

    def classify(c, p):
        n = CornerProgram(c)
        row = p['row']
        next_view = c.add('VirtualRotatorCCW', row)
        crystals, unknown = [], []
        for view in (row, next_view):
            part = c.add('VirtualAnalyzer', view)
            crystal = _eq(c, part, _CU)
            crystals.append(crystal)
            unknown.append(n.and_(crystal, _eq(c, Ref(part.node, 1), Literal('color:u'))))
        if first:
            out = {name: p[name] for name in facts}
            out.update(row=c.add('VirtualRotatorCCW', next_view), left_unknown=n.or_(*unknown),
                       left_crystal=n.or_(*crystals))
            return out
        occupied = n.not_(_eq(c, row, _NONE))
        unknown.extend(p[name] for name in ('left_unknown', 'unknown') if name in p)
        out = {'nonempty': n.or_(p['nonempty'], occupied) if z else occupied, 'unknown': n.or_(*unknown)}
        crystal = n.or_(p['left_crystal'], *crystals)
        if z == 4:
            # e051f0b 的两针界只在顶层有晶且最低晶层至少为 2 时取到。
            high = n.or_(crystal, p['high_crystal'])
            two = n.and_(crystal, n.not_(p['low_crystal']))
            out['budget'] = _choose(c, p['bottom_crystal'], _ZERO, _choose(c, two, Literal(2), high))
        else:
            out['bottom_crystal'] = p['bottom_crystal'] if z else crystal
            if z >= 1:
                out['low_crystal'] = crystal if z == 1 else p['low_crystal']
            if z >= 2:
                out['high_crystal'] = n.or_(crystal, p['high_crystal']) if z == 3 else crystal
        return out
    return _model(names, classify)


def _entry_jump():
    def choose(c, p):
        order = _choose(c, p['nonempty'], _choose(c, p['unknown'], Literal(4), Literal(2)), Literal(5))
        return {'order': _choice(c, ((Literal(1), _eq(c, p['phase'], _ZERO)),
                                     (order, _eq(c, p['phase'], Literal(1)))))}
    return _model(('phase', 'nonempty', 'unknown'), choose)


def _reply_jump():
    def choose(c, p):
        n = CornerProgram(c)
        found, exhausted = p['closure_chosen'], p['closure_exhausted']
        decide = n.and_(_eq(c, p['phase'], Literal(2)), n.or_(found, exhausted))
        closed = _choose(c, found, _choose(c, exhausted, Literal(7), Literal(3)), Literal(6))
        captured = n.and_(_eq(c, p['phase'], Literal(3)), p['snapshot_ready'])
        return {'reply': _choice(c, ((closed, decide), (Literal(8), captured)))}
    return _model(('phase', 'closure_chosen', 'closure_exhausted', 'snapshot_ready'), choose)


def _next():
    def choose(c, p):
        n = CornerProgram(c)
        hold = n.and_(_eq(c, p['order'], _NONE), _eq(c, p['reply'], _NONE))
        return {'next': _choice(c, ((p['order'], n.not_(_eq(c, p['order'], _NONE))),
                                    (p['reply'], n.not_(_eq(c, p['reply'], _NONE))), (p['phase'], hold)))}
    return _model(('phase', 'order', 'reply'), choose)


def _strobes():
    return _model((*_BITS, 'enable'), _overlap_controls)


def _state():
    c = Circuit()
    p = _inputs(c, (*_STROBES, 'next', 'a_root', 'b_root'))
    out, feedback = {}, {}
    _bank(c, p | {'reset': _ZERO}, out, feedback, 'root', _NONE, p['next'])
    phase = out['held_root']
    out['root_phase'] = _choose(c, _eq(c, phase, _NONE), _ZERO, phase)
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _phase_flags(*, terminal):
    def flags(c, p):
        n = CornerProgram(c)

        def at(name):
            return _eq(c, p['phase'], Literal(_PHASES[name]))

        if terminal:
            states = {f'root_{name}': at(name) for name in ('unknown', 'invalid', 'fault')}
        else:
            snapshot, replay = at('snapshot'), at('replay')
            states = {'direct_closure': n.or_(at('closure'), snapshot, replay), 'direct_snapshot': snapshot,
                      'direct_replay': replay, 'tail_enable': at('tail')}
        return {name: n.and_(p['enable'], value) for name, value in states.items()}
    return _model(('phase', 'enable'), flags)


def _closure():
    def select(c, p):
        n = CornerProgram(c)
        tail = n.and_(p['tail_enable'], p['tail_closure_run'])
        direct = p['direct_closure']
        mode = _choice(c, ((Literal(0), direct), (Literal(1), tail)))
        return {'closure_run': n.or_(direct, tail), 'closure_mode': mode, 'closure_top': mode}
    return _model(('direct_closure', 'tail_enable', 'tail_closure_run'), select)


def _replay():
    def select(c, p):
        n = CornerProgram(c)
        direct, tail = p['direct_replay'], p['tail_solved']
        count = _choice(c, ((Literal(0), direct), (p['tail_frame_count'], tail)))
        capture = n.or_(p['direct_snapshot'], p['tail_capture_leaf'])
        return {'replay_start': n.or_(direct, tail), 'replay_frame_count': count,
                'snapshot_ready': n.and_(capture, p['closure_chosen'])}
    return _model(('direct_replay', 'direct_snapshot', 'closure_chosen', 'tail_solved', 'tail_frame_count',
                   'tail_capture_leaf'), select)


def _status():
    terminals = ('replay_ready', 'tail_exhausted', 'root_unknown', 'root_invalid')
    faults = ('root_fault', 'tail_fault', 'replay_fault', 'support_fault')

    def collect(c, p):
        n = CornerProgram(c)
        fault = n.or_(*(p[name] for name in faults))
        done = tuple(p[name] for name in terminals)
        running = n.and_(p['enable'], n.not_(n.or_(*done)))
        normal = _choice(c, ((Literal(0), running), *((Literal(i), flag) for i, flag in enumerate(done, 1))))
        return {'status': _choose(c, fault, Literal(5), normal)}
    return _model((*terminals, *faults, 'enable'), collect)


def _components(*, factory_ports=False):
    parts = {}
    positions = _FACTS | {'row': (8, 1), 'left_unknown': (9, 1), 'left_crystal': (10, 1), 'budget': (10, 0)}
    for z in range(5):
        for first in (True, False):
            model = _order_row(z, first=first)
            ins: dict[str, Notch | tuple[int, int]] = {name: positions[name] for name in model.inputs}
            if first:
                ins['row'] = Notch(8, 2, 0, 'N')
            outs: dict[str, Notch | tuple[int, int]] = {name: positions[name] for name in model.outputs}
            if z == 4 and not first:
                for i, flag in enumerate(('nonempty', 'unknown')):
                    model.outputs[f'entry_{flag}'] = model.outputs[flag]
                    outs[f'entry_{flag}'] = Notch(8+i, 17, 0, 'S')
            name = f'row{z}' if first else f'facts{z}'
            width = 2 if z >= 3 and not first else 1
            stride, front = (1, 4) if name == 'facts1' else (2, 3)
            parts[name] = (*_place(model, width=width, inputs=ins, outputs=outs, aligned=True, stride=stride,
                                   front=front, separate=False), (2*z + int(not first) + int(z == 4), 0))
    specs = (
        ('clock', _strobes(), (3, 1), 2),
        ('state', _state(), (5, 1), 1), ('entry', _entry_jump(), (10, 1), 1),
        ('reply', _reply_jump(), (8, 3), 1), ('step', _next(), (9, 1), 1),
        ('commands', _phase_flags(terminal=False), (4, 3), 2),
        ('terminal', _phase_flags(terminal=True), (2, 3), 1),
        ('closure', _closure(), (0, 3), 1), ('replay', _replay(), (6, 3), 2), ('status', _status(), (0, 1), 2),
    )
    for name, model, pos, width in specs:
        if factory_ports:
            if name == 'closure':
                continue
            if name == 'commands':
                del model.outputs['direct_closure']
        inputs: dict[str, Notch | tuple[int, int]] | None = None
        outputs: dict[str, Notch | tuple[int, int]] | None = None
        if name in ('clock', 'state'):
            phases = {key: (8+i, 0) for i, key in enumerate(_STROBES)}
            if name == 'clock':
                inputs = {key: (8+i, 0) for i, key in enumerate(_BITS)}
                inputs['enable'] = (8, 1)
                outputs = dict(phases)
            else:
                inputs = phases | {'next': Notch(17, 8, 0, 'E')}
                outputs = {'root_phase': (10, 1)}
        if name == 'entry':
            inputs = {'phase': (8, 0), 'nonempty': Notch(8, 2, 0, 'N'), 'unknown': Notch(9, 2, 0, 'N')}
            outputs = {'order': Notch(9, 17, 0, 'S')}
        if name == 'commands':
            outputs = {'direct_replay': (8, 0), 'direct_snapshot': (9, 0),
                       'direct_closure': Notch(8, 17, 0, 'S'), 'tail_enable': Notch(9, 17, 0, 'S')}
        if name == 'status':
            inputs = {key: (8+i, 0) for i, key in enumerate(('replay_ready', 'tail_exhausted', 'tail_fault', 'replay_fault'))}
            inputs.update(support_fault=(8, 1), enable=Notch(28, 17, 0, 'S'))
            inputs.update({f'root_{key}': Notch(28+i, 2, 0, 'N') for i, key in enumerate(('unknown', 'invalid', 'fault'))})
            outputs = {'status': Notch(2, 10, 2, 'W')}
        if name == 'reply':
            inputs = {'phase': (8, 0), 'snapshot_ready': (11, 0),
                      'closure_chosen': Notch(8, 17, 1, 'S'), 'closure_exhausted': Notch(9, 17, 1, 'S')}
        if name == 'replay':
            inputs = {key: (8+i, 0) for i, key in enumerate(model.inputs)}
            inputs.update({key: Notch(5+i, 17, 0, 'S') for i, key in enumerate(inputs) if key.startswith('tail_')})
            outputs = {key: Notch(28+i, 17, 0, 'S') for i, key in enumerate(model.outputs)}
            model.outputs['snapshot_next'] = model.outputs['snapshot_ready']
            outputs['snapshot_next'] = (11, 0)
        parts[name] = (*_place(model, width=width, inputs=inputs, outputs=outputs, control=True,
                               separate=name == 'status', aligned=name != 'status', stride=2, front=3), pos)
    return parts


def build(*, factory_ports=False):
    """导出零无线根控制器及可接闭包、尾搜、配方回放的接口。"""
    parts = _components(factory_ports=factory_ports)
    closure = {} if factory_ports else {
        ('commands', 'direct_closure'): [('closure', 'direct_closure')],
        ('commands', 'tail_enable'): [('closure', 'tail_enable')],
    }
    nets = {(None, 'enable'): [(name, 'enable') for name, (_, ref, _) in parts.items() if 'enable' in ref['inputs']],
            (None, 'closure_chosen'): [('reply', 'closure_chosen'), ('replay', 'closure_chosen')],
            ('state', 'root_phase'): [(name, 'phase') for name in ('entry', 'reply', 'step', 'commands', 'terminal')],
            ('entry', 'order'): [('step', 'order')], ('reply', 'reply'): [('step', 'reply')],
            ('step', 'next'): [('state', 'next')],
            **{('clock', key): [('state', key)] for key in _STROBES},
            **closure,
            ('commands', 'direct_replay'): [('replay', 'direct_replay')],
            ('commands', 'direct_snapshot'): [('replay', 'direct_snapshot')],
            ('replay', 'snapshot_next'): [('reply', 'snapshot_ready')]}
    exposed = {('commands', 'tail_enable'): 'tail_enable', ('state', 'root_phase'): 'root_phase'}
    commands = parts['commands'][1]
    observed = ('direct_snapshot', 'direct_replay') if factory_ports else ('direct_closure', 'direct_snapshot', 'direct_replay')
    commands['observe'] = {name: commands['outputs'][name] for name in observed}
    for flag in ('root_unknown', 'root_invalid', 'root_fault'):
        nets['terminal', flag] = [('status', flag)]
        exposed['terminal', flag] = flag
    for z in range(5):
        for name in parts[f'row{z}'][1]['outputs']:
            nets[f'row{z}', name] = [(f'facts{z}', name)]
        if z < 4:
            for name in parts[f'facts{z}'][1]['outputs']:
                nets[f'facts{z}', name] = [(f'row{z+1}', name)]
    for name in ('nonempty', 'unknown'):
        nets['facts4', f'entry_{name}'] = [('entry', name)]
    ref = parts['state'][1]
    ref['observe'] = {'register': ref['outputs']['root_phase']}
    _qualify_public(parts, nets)
    bp, report = wire_in_place(parts, nets, exposed, (-1, 0, 11, 4), blank_cost=2,
                               route_attempts=96, check_single_input=True,
                               route_first=(('facts4', 'nonempty'), ('facts4', 'unknown'), ('entry', 'order')))
    for z in range(5):
        report['inputs'][f'root_row{z}'] = report['inputs'].pop(f'row{z}_row')
    for side in ('inputs', 'outputs'):
        for name in tuple(report[side]):
            start, _, signal = name.partition('_')
            if name != 'closure_chosen' and start in ('clock', 'state', 'reply', 'closure', 'replay', 'status', 'facts4'):
                report[side][signal] = report[side].pop(name)
    if factory_ports:
        report['outputs']['tail_enable'] = report['outputs'].pop('commands_tail_enable')
    bp, report = trim_unused_wires(bp, report)
    register = {'state_register': report['observe']['state_register']}
    report.update(component='order-root-ctrl-wired', phases=_PHASES, max_pin_budget=2,
                  clock=_timing(bp, report | {'observe': register}), feedback_cuts=tuple(register))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线根订单控制器')
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
