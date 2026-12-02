"""有线 S 前态枚举的四列进位和确认。"""

from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _gate, _model
from .ported_direct_root import _inputs
from .ported_join import join_components
from .ported_kg_support import _board
from .ported_layout import Notch, _Netlist, _layout
from .ported_s_bounds import _LANES

_NEW, _READY, _STEP, _END = map(Literal, range(4))
_BANK = ('reset', 'a_keep', 'a_load', 'b_keep', 'b_load')
_PHASES = dict(zip(_BITS, ((8, 0), (9, 0), (10, 0), (11, 0)), strict=True))
_BANK_SITES = dict(zip(_BANK, ((8, 0), (9, 0), (10, 0), (8, 1), (9, 1)), strict=True))
_VERTICAL = _BANK_SITES | {'end': (11, 1), 'step': (10, 2)}
_CARRY = (11, 2)
_END_SITE = (11, 1)
_HANDSHAKE = {'mode': (8, 0), 'ack': (9, 0), 'next_mode': (10, 1), 'next_ack': (11, 1)}


def _vertical(name, side):
    x, z = _VERTICAL[name]
    return Notch(x, 2 if side == 'N' else 17, z, side)


def _phase_controls(c, p):
    n = CornerProgram(c)
    p0, p1, p2, armed = (p[name] for name in _BITS)
    active = n.and_(p['enable'], armed)
    reset = n.not_(active)
    different = _gate(c, 'XOr', p0, p1)
    a_load = n.and_(active, n.and_(p2, different))
    a_keep = n.and_(active, n.or_(n.not_(p2), n.not_(different)))
    b_load = n.and_(active, n.and_(n.not_(p2), p1))
    b_keep = n.and_(active, n.or_(p2, n.not_(p1)))
    return dict(zip(_BANK, (reset, a_keep, a_load, b_keep, b_load), strict=True))


def _clock(*, synchronous=False):
    def calculate(c, p):
        bank = _phase_controls(c, p | {'enable': p['armed']}) if synchronous else _phase_controls(c, p)
        if synchronous:
            n = CornerProgram(c)
            p0, p1, p2, armed = (p[name] for name in _BITS)
            bank['a_keep'] = n.and_(armed, n.not_(n.and_(p2, n.not_(p1), p0)))
            bank['b_keep'] = n.and_(armed, n.not_(n.and_(n.not_(p2), p1, n.not_(p0))))
            bank['b_load'] = n.and_(bank['b_load'], p['enable'])
        return bank | {f'south_{name}': value for name, value in bank.items()} | {'step': p['step'], 'end': p['end']}

    model = _model((*_BITS, 'enable', 'step', 'end'), calculate)
    model.lane_nets = tuple(model.outputs[name] for name in _BANK[:4])
    ins = _PHASES | {'enable': Notch(8, 2, 0, 'N'), 'step': _vertical('step', 'S'), 'end': Notch(37, *_END_SITE, 'E')}
    out = _BANK_SITES | {f'south_{name}': _vertical(name, 'S') for name in _BANK} | {
        'step': _CARRY, 'end': _vertical('end', 'S')}
    return model, ins, out


def _bank(c, p, out, links, name, initial, update, *, restore=False):
    def pick(*terms):
        choices = tuple(_gate(c, 'If', value, enable) for value, enable in terms)
        c.aliases.append(choices)
        return choices[0]

    a, b = p[f'a_{name}'], p[f'b_{name}']
    reset = p['reset']
    if restore:
        # 保持刚接通且 A 尚未驱动时，给保持回路补一次复位值。
        n = CornerProgram(c)
        reset = n.or_(reset, n.and_(p['a_keep'], _eq(c, a, Literal(None))))
    out[f'held_{name}'] = pick((initial, reset), (a, p['a_keep']), (b, p['a_load']))
    out[f'pending_{name}'] = pick((b, p['b_keep']), (update, p['b_load']))
    links.update({f'a_{name}': f'held_{name}', f'b_{name}': f'pending_{name}'})


def _digit(shared=False):
    c = Circuit()
    p = _inputs(c, (*_BANK, 'lower', 'upper', 'step', 'a_count', 'b_count', 'end'))
    n = CornerProgram(c)
    old = p['a_count']
    full = _eq(c, old, p['upper'])
    steps = tuple(_gate(c, 'If', Literal(i + 1), _eq(c, old, Literal(i))) for i in range(5))
    c.aliases.append(steps)
    update = _choose(c, p['step'], _choose(c, full, p['lower'], steps[0]), old)
    out, feedback = {'carry': n.and_(p['step'], full)}, {}
    _bank(c, p, out, feedback, 'count', p['lower'], update, restore=shared)
    out = {'count': out['held_count'], **out, 'end': p['end']}
    model = _Netlist.from_circuit(c, p, out, feedback=feedback)
    model.feedback_nets = frozenset(model.live)
    model.outputs.update({name: model.inputs[name] for name in _BANK})
    ins = _BANK_SITES | {'step': _CARRY, 'lower': Notch(28, 2, 0, 'N'), 'upper': Notch(29, 2, 0, 'N'),
                         'end': Notch(37, *_END_SITE, 'E')}
    count = Notch(10, 2, 1, 'N') if shared else Notch(8, 17, 0, 'S')
    return model, ins, _BANK_SITES | {'carry': _CARRY, 'count': count, 'end': Notch(2, *_END_SITE, 'W')}


def _terminal(shared=False):
    c = Circuit()
    p = _inputs(c, (*_BANK, 'carry', 'a_end', 'b_end'))
    out, feedback = {}, {}
    _bank(c, p, out, feedback, 'end', Literal(0), _gate(c, 'Or', p['a_end'], p['carry']), restore=shared)
    out['exhausted'] = out['held_end']
    return (_Netlist.from_circuit(c, p, out, feedback=feedback), _BANK_SITES | {'carry': _CARRY},
            {'exhausted': Notch(2, *_END_SITE, 'W')})


def _control(shared=False):
    c = Circuit()
    p = _inputs(c, (*_BANK, 'initial', 'end', 'next_mode', 'next_ack', 'a_mode', 'b_mode', 'a_ack', 'b_ack'))
    n = CornerProgram(c)
    mode = p['a_mode']
    exhausted = n.or_(p['end'], _eq(c, mode, _END))
    out = {'ready': n.and_(_eq(c, mode, _READY), n.not_(exhausted)),
           'exhausted': exhausted, 'step': _eq(c, mode, _STEP)}
    feedback = {}
    _bank(c, p, out, feedback, 'mode', p['initial'], p['next_mode'], restore=shared)
    _bank(c, p, out, feedback, 'ack', Literal(1), p['next_ack'])
    out.update(mode=out['held_mode'], ack=out['held_ack'])
    if shared:
        out['request_exhausted'] = exhausted
    model = _Netlist.from_circuit(c, p, out, feedback=feedback)
    model.feedback_nets = frozenset(model.live)
    ins = {name: _vertical(name, 'N') for name in (*_BANK, 'end')} | {
        'initial': Notch(17, 8, 0, 'E'),
        'next_mode': _HANDSHAKE['next_mode'], 'next_ack': _HANDSHAKE['next_ack']}
    out = {'ready': Notch(9, 17, 0, 'S'), 'exhausted': Notch(10, 17, 0, 'S'), 'step': _vertical('step', 'N'),
           **{name: Notch(2, *_HANDSHAKE[name], 'W') for name in ('mode', 'ack')}}
    if shared:
        out['request_exhausted'] = Notch(2, 10, 0, 'W')
    return model, ins, out


def _choices(filtered, shared):
    def decide(c, p):
        n = CornerProgram(c)
        new = _eq(c, p['mode'], _NEW)
        ready = _eq(c, p['mode'], _READY)
        step = _eq(c, p['mode'], _STEP)
        confirmed = n.and_(ready, n.and_(p['ack'], p['advance']))
        hold = _choose(c, confirmed, _STEP, p['mode'])
        inspect = _choose(c, n.and_(p['addition'], p['support']), _READY, _STEP) if filtered else _READY
        if shared:
            inspect = _choose(c, p['support_ready'], inspect, _NEW)
        settle = _choose(c, new, inspect, _choose(c, step, _NEW, hold))
        rearm = n.or_(n.not_(p['advance']), n.and_(p['ack'], n.not_(confirmed)))
        out = {'next_mode': settle, 'next_ack': rearm}
        if shared:
            active = n.and_(p['enable'], p['armed'])
            available = n.not_(p['exhausted'])
            out['s_req'] = n.and_(active, available, new)
        return out

    names = ('mode', 'ack', 'advance') + (('addition', 'support') if filtered else ())
    model = _model(names + (('support_ready', 'enable', 'armed', 'exhausted') if shared else ()), decide)
    model.feedback_nets = frozenset(model.live)
    east = 37 if shared else 17
    ins = {name: Notch(east, *_HANDSHAKE[name], 'E') for name in ('mode', 'ack')} | {'advance': (8, 0)}
    if filtered:
        ins.update(addition=Notch(8, 17, 0, 'S'), support=Notch(9, 17, 0, 'S'))
    outs: dict[str, tuple[int, int] | Notch] = {name: _HANDSHAKE[name] for name in ('next_mode', 'next_ack')}
    if shared:
        ins['support_ready'] = Notch(28, 17, 0, 'S')
        ins.update({name: Notch(8 + i, 2, 0, 'N') for i, name in enumerate(('enable', 'armed'))})
        ins['exhausted'] = Notch(east, 10, 0, 'E')
        outs['s_req'] = Notch(11, 2, 0, 'N')
    return model, ins, outs


def _place(spec, width, lanes, stride, front, aligned):
    model, inputs, outputs = spec
    ins = {n: p if isinstance(p, Notch) else Notch(2, p[0], p[1], 'W') for n, p in inputs.items()}
    outs = {n: p if isinstance(p, Notch) else Notch(width * 20 - 3, p[0], p[1], 'E') for n, p in outputs.items()}
    units = model.feedback_units or model.units()
    return _board(*_layout(model, units, f'Foundation_1x{width}', 0, stride, lanes, ins, outs, front=front,
                           align_columns=aligned, route_budget=950))


def build_counter(filtered=False, *, shared=False, synchronous=False):
    """两组寄存器交替装载，依次提交 q3 到 q0 的进位。"""
    digit = _place(_digit(shared), 2, _LANES[3 if shared else 1], 1, 2, False)
    stride, front = (1, 2) if synchronous else (4, 0)
    clock = _place(_clock(synchronous=synchronous), 2, _LANES[2], stride, front, False)
    final = _place(_terminal(shared), 1, _LANES[1], 1, 0 if shared else 2, False)
    control = _place(_control(shared), 1, (*_LANES[1], (14, 2)), 3, 4, True)
    width, lanes, stride, front = (2, _LANES[2], 1, 0) if shared else (
        (1, _LANES[0], 2, 3) if filtered else (1, _LANES[1], 1, 2)
    )
    choice = _place(_choices(filtered, shared), width, lanes, stride, front, False)
    if shared:
        final[1]['observe'] = {'register_end': final[1]['outputs']['exhausted']}
        control[1]['observe'] = {
            'next_mode': control[1]['inputs']['next_mode'],
            'register_exhausted': control[1]['outputs']['request_exhausted'],
            **{f'register_{name}': control[1]['outputs'][name] for name in ('mode', 'ack')},
        }
    parts = {'clock': (*clock, (1, 0)), 'end': (*final, (11, 0)),
             'state': (*control, (1, 1)), 'choice': (*choice, (-1 if shared else 0, 1))}
    parts.update({f'digit{q}': (*digit, (3 + 2 * (3 - q), 0)) for q in range(4)})
    chain = ('clock', 'digit3', 'digit2', 'digit1', 'digit0', 'end')
    links = []
    for left, right in zip(chain, chain[1:]):
        links.extend((left, name, right, name) for name in _BANK)
        links.append((left, 'step' if left == 'clock' else 'carry', right, 'carry' if right == 'end' else 'step'))
        links.append((right, 'exhausted' if right == 'end' else 'end', left, 'end'))
    links.extend(('clock', f'south_{name}', 'state', name) for name in _BANK)
    links.extend((('clock', 'end', 'state', 'end'), ('state', 'step', 'clock', 'step')))
    links.extend(('state', n, 'choice', n) for n in ('mode', 'ack'))
    if shared:
        links.append(('state', 'request_exhausted', 'choice', 'exhausted'))
    links.extend(('choice', n, 'state', n) for n in ('next_mode', 'next_ack'))
    bp, report = join_components(parts, links)
    request_inputs = {'choice_enable': 'request_enable', 'choice_armed': 'request_armed'}
    report['inputs'] = {
        request_inputs.get(name, name.removeprefix('clock_').removeprefix('choice_').removeprefix('state_')): port
        for name, port in report['inputs'].items()
    }
    outputs = report['outputs']
    report['outputs'] = {n: outputs[f'state_{n}'] for n in ('ready', 'exhausted')} | {
        f'count{q}': outputs[f'digit{q}_count'] for q in range(4)}
    report['observe'].update({f'register{q}': report['outputs'][f'count{q}'] for q in range(4)})
    if filtered:
        report['observe'].update({f'sampled_{name}': report['inputs'][name] for name in ('addition', 'support')})
    if shared:
        report['outputs']['s_req'] = outputs['choice_s_req']
        report['observe']['sampled_support_ready'] = report['inputs']['support_ready']
    return bp, report
