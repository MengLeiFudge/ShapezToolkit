"""有线枚举 Pin 顶盖掩码及各列成员。"""

import argparse
from enum import IntEnum
from pathlib import Path

from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _lt, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import wire_in_place
from .ported_join import join_components
from .ported_layout import Notch, _Netlist
from .ported_pin_catalog import _RULES, _tile
from .ported_pin_control import _hold, _idle, _is
from .ported_pin_enum import _BANK, _NONE, _ONE, _ZERO, _choice, _overlap_controls, _place, _register, _timing
from .ported_pin_layer_ctrl import _edge
from .ported_pin_source import _CRYSTAL_CELL, _PLAIN, _cap_domains, _cap_high, _cap_low, _place_model
from .ported_s_counter import _bank


class Phase(IntEnum):
    FAMILY = 0
    MEMBER_STEP = 1
    MASK_STEP = 2
    IMAGE_CLEAR = 3
    IMAGE = 4
    TEMPLATE = 5
    DESCENT_CLEAR = 6
    DESCENT = 7
    MEMBER_WAIT = 8
    MEMBER = 9
    END = 10


_P = Phase
_CLOCK = dict(zip(_BANK, ((8, 0), (9, 0), (10, 0), (11, 0)), strict=True))
_CARRY = (*_BANK, 'carry', 'live', 'full')
_RANK = {'phase': (8, 1), 'jump': (9, 1), 'plan_clean': (10, 1)}
_ALIGNED_LANES = ((4, 2), (6, 1), (10, 0), (11, 2))
_OFFSET_LANES = ((4, 0), (8, 1), (11, 2), (13, 0))
_ALIGNED = dict(stride=3, front=4, aligned=True, lanes=_ALIGNED_LANES)


def _omit_ports(bp, ports, names):
    for name in names:
        index, pin = ports.pop(name)
        entries = bp['BP']['Entries'][index]['B']['Entries']
        position = pin['X'], pin['Y'], pin['L']
        entries[:] = [e for e in entries if (e['X'], e['Y'], e.get('L', 0)) != position]


def _permit():
    seam = {'col': (9, 0), 'member': (11, 0), 'upper': (11, 1), 'code': (10, 1)}
    last_seam = seam | {'basic': (9, 1)}
    stages = (
        ('low', _cap_low(_cap_domains()), seam, 2, 3, False),
        ('high', _cap_high(False), last_seam, 2, 3, False),
        ('end', _cap_high(True), {n: seam[n] for n in ('col', 'member')} |
         {'can_crystal': (11, 1), 'can_pin': (10, 1)}, 1, 3, True),
    )
    parts = {}
    links = []
    for i, (name, model, outputs, stride, front, aligned) in enumerate(stages):
        native, report = _place_model(model, last_seam, outputs, 1, stride=stride, front=front,
                                      limit=0 if aligned else 2, aligned=aligned)
        _omit_ports(native, report['inputs'], ('member',))
        _omit_ports(native, report['outputs'], ('member', 'col') if aligned else ('member',))
        parts[name] = native, report, (i, 0)
        if i:
            links.extend((stages[i - 1][0], n, name, n) for n in report['inputs'])
    bp, report = join_components(parts, links)
    report['inputs'] = {'col': report['inputs']['low_col']}
    report['outputs'] = {'permitted': report['outputs']['end_can_crystal'], 'pin': report['outputs']['end_can_pin']}
    return bp, report


def _qualify(first, last):
    def calculate(c, p):
        n = CornerProgram(c)
        row = c.add('VirtualRotator', p['row']) if first else p['row']
        top = c.add('VirtualAnalyzer', row)
        mask = _is_marked(c, p['bits'])
        permitted = n.and_(p['permitted'], n.not_(_eq(c, top, _CRYSTAL_CELL)))
        pin = p['pin']
        blocked = n.and_(mask, n.not_(permitted))
        bad = blocked if first else n.or_(p['bad'], blocked)
        limit = _choice(c, ((_ZERO, mask), (Literal(2), n.and_(n.not_(mask), pin)),
                            (_ONE, n.and_(n.not_(mask), n.not_(pin)))))
        return {'limit': limit} | ({'legal': n.not_(bad)} if last else
                                   {'row': c.add('VirtualRotator', row),
                                    'bits': c.add('VirtualRotator', p['bits']), 'bad': bad})
    return _model(('pin', 'permitted', 'row', 'bits') + (() if first else ('bad',)), calculate)


def _is_marked(c, bits):
    return _eq(c, c.add('VirtualAnalyzer', bits), _PLAIN)


def _digit(first):
    c = Circuit()
    base = (*_BANK, 'carry', 'live', 'limit', 'a_member', 'b_member')
    p = _inputs(c, base + (() if first else ('full',)))
    n = CornerProgram(c)
    old = p['a_member']
    full = _eq(c, old, p['limit'])
    more = _choice(c, ((_ONE, _is(c, old, 0)), (Literal(2), _is(c, old, 1))))
    move = _choose(c, full, _ZERO, more)
    update = _choose(c, p['live'], _choose(c, p['carry'], move, old), _ZERO)
    out, feedback = {}, {}
    _bank(c, p | {'reset': _ZERO}, out, feedback, 'member', _NONE, update)
    out['member'] = _choose(c, p['live'], out['held_member'], _ZERO)
    out['full'] = full if first else n.and_(p['full'], full)
    out['carry'] = n.and_(p['carry'], full)
    model = _Netlist.from_circuit(c, p, out, feedback=feedback)
    model.outputs.update({n: model.inputs[n] for n in (*_BANK, 'live')})
    return model


def _mask_table(next_value):
    def bits(mask):
        # 从 q3 到 q0 逐列读取，第一块许可板先看 q3。
        row = ''.join('Ru' if mask & 1 << q else 'Cu' for q in range(4))
        return _RULES.rotate(_RULES.parse(row), 1)
    table = tuple((i, i - 1 if next_value else bits(i)) for i in range(16))
    table += ((None, 14 if next_value else bits(15)),)
    bp, report = _tile(table, first=True)
    report['inputs'] = {'mask': report['inputs']['word']}
    page = report['outputs'].pop('page')
    report['outputs']['next' if next_value else 'bits'] = page
    return bp, report


def _mask_bank():
    c = Circuit()
    p = _inputs(c, (*_BANK, 'step', 'decrement', 'a_mask', 'b_mask'))
    out, feedback = {}, {}
    update = _choose(c, p['step'], p['decrement'], p['a_mask'])
    _bank(c, p | {'reset': _ZERO}, out, feedback, 'mask', _NONE, update)
    out['mask_raw'] = out['held_mask']
    n = CornerProgram(c)
    active = n.or_(*(p[key] for key in _BANK))
    value = _choose(c, _eq(c, out['held_mask'], _NONE), Literal(15), out['held_mask'])
    out['mask'] = _choose(c, n.and_(active, n.not_(_is(c, out['held_mask'], -1))), value, _ZERO)
    return _Netlist.from_circuit(c, p, out, feedback=feedback)


def _family():
    def choose(c, p):
        n = CornerProgram(c)
        idle = _idle(c, p['phase'])
        request = n.and_(_is(c, p['plan'], 1), _idle(c, p['reject']))
        checking = n.and_(idle, request)
        end = _is(c, p['mask_raw'], -1)
        inspect = n.and_(checking, n.not_(end))
        jump = _choice(c, ((Literal(int(_P.END)), n.and_(checking, end)),
                           (Literal(int(_P.IMAGE_CLEAR)), n.and_(inspect, p['legal'])),
                           (Literal(int(_P.MASK_STEP)), n.and_(inspect, n.not_(p['legal']))),
                           (_ZERO, _is(c, p['phase'], _P.MASK_STEP))))
        return dict(phase=p['phase'], jump=jump, plan_clean=request, row=p['target4'])
    return _model(('phase', 'mask_raw', 'legal', 'plan', 'reject', 'target4'), choose)


def _filters():
    def choose(c, p):
        n = CornerProgram(c)
        ready, ok = p['filter_ready'], p['filter_ok']
        clear = _idle(c, ready)
        done = _is(c, ready, 1)
        yes, no = (n.and_(done, _is(c, ok, value)) for value in (1, 0))
        phase = p['phase']
        image, descent = (_is(c, phase, value) for value in (_P.IMAGE, _P.DESCENT))
        jump = _choice(c, ((Literal(int(_P.IMAGE)), n.and_(_is(c, phase, _P.IMAGE_CLEAR), clear)),
                           (Literal(int(_P.DESCENT)), n.and_(_is(c, phase, _P.DESCENT_CLEAR), clear)),
                           (Literal(int(_P.TEMPLATE)), n.and_(image, yes)),
                           (Literal(int(_P.MEMBER_WAIT)), n.and_(descent, yes)),
                           (Literal(int(_P.MASK_STEP)), n.and_(n.or_(image, descent), no)),
                           (p['jump'], _ONE)))
        return dict(phase=p['phase'], jump=jump, plan_clean=p['plan_clean'])
    return _model((*_RANK, 'filter_ready', 'filter_ok'), choose)


def _attempts():
    def choose(c, p):
        n = CornerProgram(c)
        remaining = p['remaining_pins']
        recurse = n.and_(_lt(c, _ZERO, remaining), _lt(c, remaining, Literal(4)))
        phase = p['phase']
        template = n.and_(_is(c, phase, _P.TEMPLATE), _is(c, p['miss'], 1))
        member = n.and_(_is(c, phase, _P.MEMBER), _is(c, p['miss'], 2))
        next_mask = n.or_(n.and_(template, n.not_(recurse)), n.and_(member, p['full']))
        jump = _choice(c, ((Literal(int(_P.DESCENT_CLEAR)), n.and_(template, recurse)),
                           (Literal(int(_P.MASK_STEP)), next_mask),
                           (Literal(int(_P.MEMBER)), n.and_(_is(c, phase, _P.MEMBER_WAIT), p['plan_clean'])),
                           (Literal(int(_P.MEMBER_WAIT)), _is(c, phase, _P.MEMBER_STEP)),
                           (Literal(int(_P.MEMBER_STEP)), n.and_(member, n.not_(p['full']))),
                           (p['jump'], _ONE)))
        return {'next': _hold(c, p['phase'], jump)}
    return _model((*_RANK, 'miss', 'remaining_pins', 'full'), choose)


def _publish():
    def emit(c, p):
        n = CornerProgram(c)
        phase = p['phase']
        member, end, template = (_is(c, phase, ph) for ph in (_P.MEMBER, _P.END, _P.TEMPLATE))
        im, de = (_is(c, phase, ph) for ph in (_P.IMAGE, _P.DESCENT))
        step = _is(c, phase, _P.MEMBER_STEP)
        return dict(plan_ready=n.and_(n.or_(member, end, template), _is(c, p['ask'], 1)),
                    kind=_choice(c, ((_ZERO, n.not_(n.or_(member, template))), (_ONE, template), (Literal(2), member))),
                    filter_request=_choice(c, ((_ZERO, n.not_(n.or_(im, de))), (_ONE, im), (Literal(2), de))),
                    live=n.or_(member, step, _is(c, phase, _P.MEMBER_WAIT)),
                    carry=step, mask_step=_is(c, phase, _P.MASK_STEP))
    return _model(('phase', 'ask'), emit)


def _components(*, synchronous=False):
    def place(model, point, width, inputs, outputs, **profile):
        return (*_place(model, width=width, control=True, inputs=inputs, outputs=outputs, **profile), point)

    def clock(c, p):
        n = CornerProgram(c)
        active = n.and_(p['enable'], p['tuple_ready'])
        phases = _overlap_controls(c, p | {'enable': p['armed'] if synchronous else active})
        if synchronous:
            # 失去当前四列候选时，只在 B 组装载相清空寄存器。
            phases['b_load'] = n.and_(phases['b_load'], active)
        return phases | {f'{prefix}_{key}': value for prefix in ('mask', 'digit') for key, value in phases.items()}

    parts = {}
    phase_bank = _register(('phase',))
    phase_bank.outputs['publish'] = phase_bank.outputs['phase']
    parts['clock'] = place(_model((*_BITS, 'enable', 'tuple_ready'), clock), (0, -2), 2,
                           _edge((*_BITS, 'enable', 'tuple_ready'), 'N'),
                           _CLOCK | _edge(tuple(f'mask_{n}' for n in _BANK), 'S') |
                           _edge(tuple(f'digit_{n}' for n in _BANK), 'N', offset=12), **_ALIGNED)
    parts['state'] = place(phase_bank, (2, -2), 1, _CLOCK | _edge(('data_phase',), 'N'),
                           {'phase': _RANK['phase'], **_edge(('publish',), 'S', offset=1)})
    family = _family()
    family.outputs['ask'] = family.inputs['plan']
    family.outputs['miss'] = family.inputs['reject']
    parts['family'] = place(family, (3, -2), 2,
                           {'phase': _RANK['phase']} | _edge(('mask_raw', 'legal'), 'S', offset=16) |
                           _edge(('plan', 'reject', 'target4'), 'N'), _RANK | _edge(('ask', 'row'), 'S', offset=12) |
                           _edge(('miss',), 'N', offset=12),
                           separate=False, front=5)
    parts['filter'] = place(_filters(), (5, -2), 2, _RANK | _edge(('filter_ready', 'filter_ok'), 'N', offset=12),
                           _RANK, **_ALIGNED)
    attempt_inputs = _RANK | _edge(('miss', 'remaining_pins'), 'N', offset=12) | _edge(('full',), 'S', offset=20)
    parts['attempt'] = place(_attempts(), (7, -2), 2, attempt_inputs, _edge(('next',), 'N', offset=4),
                            separate=False, front=3, lanes=_OFFSET_LANES)
    parts['mask'] = place(_mask_bank(), (0, -1), 2, _edge(_BANK, 'N') | _edge(('step', 'decrement'), 'N', offset=12),
                          {'mask_raw': (8, 0), 'mask': Notch(2, 8, 0, 'W')})
    parts['decoder'] = (*_mask_table(False), (2, -1))
    parts['previous'] = (*_mask_table(True), (3, -1))
    publish = _publish()
    publish_pins = _edge(tuple(publish.outputs), 'S', offset=12)
    publish_pins |= {'plan_ready': (8, 1), 'kind': (9, 1), 'filter_request': (10, 1)}
    parts['publish'] = place(publish, (5, -1), 2, {'phase': (8, 0), **_edge(('ask',), 'N')},
                             publish_pins, separate=False, stride=4, front=4, lanes=_ALIGNED_LANES)
    permit = _permit()
    digit_profiles = (dict(front=3, lanes=_OFFSET_LANES), _ALIGNED, _ALIGNED, {})
    for i, q in enumerate(reversed(range(4))):
        first, last = i == 0, i == 3
        report = dict(permit[1], inputs={f'col{q}': permit[1]['inputs']['col']})
        parts[f'permit{q}'] = (permit[0], report, (0, i))
        if q == 1:
            for name, x in (('lane', 3), ('digit', 5)):
                native, report, _ = parts[f'{name}2']
                parts[f'{name}1'] = native, dict(report, outputs=report['outputs'].copy()), (x, i)
            continue
        qualify = _qualify(first, last)
        streams = ('row', 'bits', 'bad')
        ins = {'pin': (10, 1), 'permitted': (11, 1)}
        ins |= _edge(tuple(n for n in streams if n in qualify.inputs), 'N', offset=12)
        outs = {'limit': (8, 1)} | _edge(tuple(n for n in streams if n in qualify.outputs), 'S', offset=12)
        if last:
            outs['legal'] = (9, 1)
        lane_profile = dict(stride=1, front=2, lanes=_OFFSET_LANES) if last else dict(front=5)
        parts[f'lane{q}'] = place(qualify, (3, i), 2, ins, outs, separate=False, **lane_profile)
        digit = _digit(first)
        keys = _edge(_CARRY, 'N')
        if first:
            keys |= {'carry': Notch(28, 2, 1, 'N'), 'live': Notch(31, 2, 0, 'N')}
        ins = {'limit': (8, 1)} | {n: keys[n] for n in _CARRY if n in digit.inputs}
        outs = {'member': (10, 0)} | {n: pin for n, pin in _edge(_CARRY, 'S').items() if n in digit.outputs}
        if last:
            outs |= {'full': (9, 1), **_edge(('member',), 'S', offset=12)}
        part = place(digit, (5, i), 2, ins, outs, **digit_profiles[i])
        if last:
            _omit_ports(part[0], part[1]['outputs'], (*_BANK, 'carry', 'live'))
        parts[f'digit{q}'] = part
    return parts


def build(*, synchronous=False):
    """生成顶盖过滤请求和模板／成员参数枚举。"""
    parts = _components(synchronous=synchronous)
    for q in range(4):
        report = parts[f'digit{q}'][1]
        report['outputs'][f'member{q}'] = report['outputs'].pop('member')
    # 目标顶层与计划请求同侧进入，随后与译码的掩码逐列核验。
    observe = {'state': ('phase', 'publish'), 'mask': ('mask_raw',)}
    for part, names in observe.items():
        parts[part][1]['observe'] = {n: parts[part][1]['outputs'][n] for n in names}

    nets = {}

    def connect(a, n, *targets):
        nets.setdefault((a, n), []).extend(targets)

    connect('attempt', 'next', ('state', 'data_phase'))
    for name in _BANK:
        connect('clock', name, ('state', name))
        connect('clock', f'mask_{name}', ('mask', name))
        connect('clock', f'digit_{name}', ('digit3', name))
    connect('state', 'phase', ('family', 'phase'))
    connect('state', 'publish', ('publish', 'phase'))
    connect('family', 'ask', ('publish', 'ask'))
    connect('family', 'miss', ('attempt', 'miss'))
    for n in _RANK:
        connect('family', n, ('filter', n))
        connect('filter', n, ('attempt', n))
    connect('publish', 'mask_step', ('mask', 'step'))
    connect('previous', 'word', ('family', 'mask_raw'))
    connect('mask', 'mask_raw', ('decoder', 'mask'))
    connect('decoder', 'word', ('previous', 'mask'))
    connect('previous', 'next', ('mask', 'decrement'))
    connect('decoder', 'bits', ('lane3', 'bits'))
    connect('family', 'row', ('lane3', 'row'))
    connect('publish', 'live', ('digit3', 'live'))
    connect('publish', 'carry', ('digit3', 'carry'))
    connect('lane0', 'legal', ('family', 'legal'))
    connect('digit0', 'full', ('attempt', 'full'))
    for q in range(4):
        for port in ('pin', 'permitted'):
            connect(f'permit{q}', port, (f'lane{q}', port))
        connect(f'lane{q}', 'limit', (f'digit{q}', 'limit'))
        if q:
            for n in ('row', 'bits', 'bad'):
                connect(f'lane{q}', n, (f'lane{q-1}', n))
            for n in _CARRY:
                connect(f'digit{q}', n, (f'digit{q-1}', n))
    bp, report = wire_in_place(parts, nets, {}, (-1, -4, 10, 6), blank_cost=3)
    report.update(component='pin-cap-plan-wired', clock=_timing(bp, report))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成有线顶盖掩码与成员枚举器')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
