"""叶端配方的原生组合通路，复用旧发令方法的单步语义。"""

from functools import cache
from pathlib import Path

from ...synthesis import column_build
from ...synthesis.corner_release_steps import corner_release_word
from ...synthesis.physics import Rules
from ...synthesis.release_packet import release_handoff_word
from ..circuit import Circuit, Literal, Ref, constant
from ..compiler_frontend import compile_field_methods
from ..corner_program import CornerProgram
from ._lower import Lowering, _Value
from .ported_closure_logic import _choose, _eq, _gate, _lt
from .ported_direct_root import _inputs
from .ported_layout import _Netlist
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice

_RULES = Rules()
_SOURCE = Path(column_build.__file__).resolve().parent
CLOCKS = ('a_keep', 'a_load', 'b_keep', 'b_load')
HEIGHTS = tuple(f'h{q}' for q in range(4))
ROWS = tuple(f'row{z}' for z in range(5))
WORDS = tuple(f'word{q}' for q in range(4))
PACKET = ('opcode', 'a', 'b', 'destination', 'base', 'color')
MINUS_ONE = Literal(-1)


@cache
def _program(file, method):
    return compile_field_methods(_SOURCE / (file + '.py'), {method: method})[0][method]


def call(c, file, method, p, **bindings):
    program = _program(file, method)
    compiler = Lowering(program)
    compiler.circuit = c
    args = compiler.functions[method].inputs
    inputs = p | bindings
    return compiler.invoke(method, tuple(_Value(arg.type, inputs[arg.name]) for arg in args)).signal


def part(names, calculate):
    c = Circuit()
    p = _inputs(c, names)
    outputs = calculate(c, p)
    # 保留声明的接口顺序，去掉内联消化后未使用的外口。
    outputs = {name: c.add('ConstantSignal', config=constant(value.value)) if isinstance(value, Literal) else value
               for name, value in outputs.items()}
    model = _Netlist.from_circuit(c, p, outputs)
    model.inputs = {name: net for name, net in model.inputs.items() if net in model.live}
    return model


def indexed(c, index, values):
    return _choice(c, tuple((value, _eq(c, index, Literal(i))) for i, value in enumerate(values)))


def table(c, index, values):
    n = CornerProgram(c)
    groups = {}
    for key, value in enumerate(values):
        if value is not None:
            groups.setdefault(value, []).append(_eq(c, index, Literal(key)))
    return _choice(c, tuple((Literal(value), n.or_(*bits)) for value, bits in groups.items()))


def pair_position(c, p):
    return {'column': table(c, p['job'], (0, 1, -1, 2, 3, -1, -1, -1, -1, -1)),
            'destination': table(c, p['job'], (0, 1, 0, 1, 2, 1, 0, 0, 0, 0))}


def pair_presence(c, p):
    n = CornerProgram(c)
    h0, h1, h2, h3 = (_lt(c, _ZERO, p[name]) for name in HEIGHTS)
    return {'col_present': _lt(c, _ZERO, p['height']), 'h0_present': h0, 'h1_present': h1,
            'h2_present': h2, 'h3_present': h3, 'front': n.or_(h0, h1), 'back': n.or_(h2, h3)}


def pair_kind(c, p):
    n = CornerProgram(c)
    job = p['job']
    front, back = p['front'], p['back']
    flags = (n.and_(p['col_present'], _lt(c, MINUS_ONE, p['column'])),
             n.or_(n.and_(_eq(c, job, Literal(2)), front), n.and_(_eq(c, job, Literal(5)), back)),
             n.and_(_eq(c, job, Literal(6)), n.or_(front, back)),
             _eq(c, job, Literal(7)), n.and_(_eq(c, job, Literal(8)), p['alternate']))
    return {'kind': _choose(c, n.or_(*flags), _choice(c, tuple((Literal(i), flag)
                    for i, flag in enumerate(flags, 1))), _ZERO)}


def pair_side(c, p, side):
    n = CornerProgram(c)
    job = p['job']
    front, back = p['front'], p['back']
    if side == 'left':
        zero = n.or_(n.and_(_eq(c, job, Literal(2)), p['h0_present']), n.and_(_eq(c, job, Literal(6)), front),
                     n.and_(_eq(c, job, Literal(7)), n.or_(front, back)),
                     n.and_(_eq(c, job, Literal(8)), p['alternate']))
        one = n.and_(_eq(c, job, Literal(5)), p['h2_present'])
        result = _choose(c, zero, _ZERO, _choose(c, one, _ONE, MINUS_ONE))
    else:
        two = n.and_(_eq(c, job, Literal(5)), p['h3_present'])
        one = n.or_(n.and_(_eq(c, job, Literal(2)), p['h1_present']), n.and_(_eq(c, job, Literal(6)), back),
                    _eq(c, job, Literal(7)))
        result = _choose(c, two, Literal(2), _choose(c, one, _ONE, MINUS_ONE))
    return {side: result}


def corner_call(c, p, fields):
    return {name: call(c, 'corner_jobs', f'corner_{name}', p, phase=p['work'], main=p['destination'],
                       counterclockwise=p['ccw']) for name in fields}


def select_column(c, p):
    column = p['column']
    return {'height': indexed(c, column, tuple(p[name] for name in HEIGHTS)),
            'word': indexed(c, column, tuple(p[name] for name in WORDS)),
            'ccw': call(c, 'corner_jobs', 'corner_column_ccw', p)}


def markers(c, p):
    empty = Literal(_RULES.parse('Cu------'))
    cursor = p['word']
    out = {}
    for z in reversed(range(5)):
        lower = c.add('VirtualUnstacker', cursor)
        cell = Ref(lower.node, 1)
        out[f'mark{z}'] = _choose(c, _lt(c, Literal(z), p['height']), cell, empty)
        cursor = lower
    return dict(reversed(tuple(out.items())))


def crystal_gaps(c, p):
    n = CornerProgram(c)
    empty = Literal(_RULES.parse('Cu------'))
    ice = Literal(_RULES.parse('Wu------'))
    selected = MINUS_ONE
    highest = MINUS_ONE
    for z in range(5):
        crystal = _eq(c, p[f'mark{z}'], ice)
        highest = _choose(c, crystal, Literal(z), highest)
        if z >= 2:
            gap = n.and_(crystal, _eq(c, p[f'mark{z-1}'], empty))
            selected = _choose(c, gap, Literal(z), selected)
    return {'crystal': selected, 'highest': highest}


def far_layer(c, p, levels):
    n = CornerProgram(c)
    empty = Literal(_RULES.parse('Cu------'))
    return {f'empty_below{levels[0]}': n.or_(*(n.and_(_lt(c, Literal(z - 1), p['highest']),
             _eq(c, p[f'mark{z}'], empty)) for z in levels))}


def corner_properties(c, p):
    n = CornerProgram(c)
    empty, pin, ordinary = (Literal(_RULES.parse(code)) for code in ('Cu------', 'Su------', 'Ru------'))
    crystal = p['crystal']
    gap = _lt(c, MINUS_ONE, crystal)
    land2 = n.and_(_eq(c, crystal, Literal(4)), _eq(c, p['mark2'], ordinary))
    land1 = n.and_(_lt(c, Literal(2), crystal), _eq(c, p['mark1'], ordinary), n.not_(land2))
    landing = _choice(c, ((MINUS_ONE, n.not_(gap)), (Literal(2), land2), (Literal(1), land1),
                          (_ZERO, n.and_(gap, n.not_(n.or_(land2, land1))))))
    suspended = n.or_(n.and_(land1, _eq(c, p['mark0'], empty)), n.and_(land2, _eq(c, p['mark1'], empty)))
    pins = _ZERO
    prefix = _eq(c, p['mark0'], pin)
    for z in range(5):
        if z:
            prefix = n.and_(prefix, _eq(c, p[f'mark{z}'], pin))
        pins = _choose(c, prefix, Literal(z + 1), pins)
    return {'landing': landing, 'suspended': suspended, 'pins': pins}


def ordinary_selector(c, p):
    n = CornerProgram(c)
    base = _lt(c, MINUS_ONE, p['highest'])
    work = p['work']
    permit = n.or_(n.and_(_eq(c, work, _ONE), base, _lt(c, _ZERO, p['pins'])), _eq(c, work, Literal(2)),
                   n.and_(n.or_(_eq(c, work, Literal(3)), _eq(c, work, Literal(4))), p['far']))
    return {'ordinary_selector': _gate(c, 'If', p['ordinary_lookup'], permit)}


def selector(c, p):
    n = CornerProgram(c)
    work = p['work']
    corner = _eq(c, p['kind'], _ONE)
    operation = _choose(c, p['suspended'], p['suspended_selector'], p['ordinary_selector'])
    special = _choice(c, ((_ONE, n.and_(_eq(c, work, _ZERO), _lt(c, MINUS_ONE, p['highest']))),
                          (Literal(2), n.and_(_eq(c, work, Literal(14)), n.not_(p['ccw'])))))
    native = _choice(c, ((operation, _ONE), (special, _ONE)))
    return {'selector': _choose(c, corner, _choose(c, _eq(c, native, _NONE), _ZERO, native), p['pair_selector'])}


def counters(c, p):
    return {'level': _choose(c, _eq(c, p['selector'], _ONE), p['dense_level'], p['append_level'])}


def steps(c, p):
    n = CornerProgram(c)
    step, mode = p['step'], p['selector']
    limit = _choice(c, ((_ZERO, _eq(c, mode, _ZERO)), (Literal(20), _eq(c, mode, _ONE)),
                        (Literal(5), _eq(c, mode, Literal(3))), (Literal(10), _eq(c, mode, Literal(4))),
                        (Literal(18), n.and_(_eq(c, mode, Literal(2)), _eq(c, p['stage'], _ONE))),
                        (Literal(4), n.and_(_eq(c, mode, Literal(2)), _eq(c, p['stage'], Literal(2)))),
                        (Literal(5), n.and_(_eq(c, mode, Literal(2)), n.not_(n.or_(
                            _eq(c, p['stage'], _ONE), _eq(c, p['stage'], Literal(2))))))))
    return {'terminal': n.not_(_lt(c, step, limit))}


def position(c, p):
    """为主列、位移落点和逐层尾料产生查询地址。"""
    n = CornerProgram(c)
    dense = _eq(c, p['selector'], _ONE)
    above = n.and_(dense, p['suspended'])
    return {'row_index': _choose(c, above, table(c, p['level'], (1, 2, 3, 4, -1)), p['level'])}


def turn_column(c, p):
    row = p['input_row']
    ccw = c.add('VirtualRotatorCCW', row)
    opposite = c.add('VirtualRotatorCCW', ccw)
    return {'selected': indexed(c, p['column'], (row, ccw, opposite, c.add('VirtualRotator', row)))}


def _cut_cell(c, row):
    half = c.add('VirtualHalfCutter', row)
    turn = c.add('VirtualRotator', half)
    return c.add('VirtualRotatorCCW', c.add('VirtualHalfCutter', turn))


def select_row(c, p, index, name):
    return {name: indexed(c, p[index], tuple(p[key] for key in ROWS if key in p))}


def labels(c, p):
    n = CornerProgram(c)
    row = p['selected']
    material = c.add('VirtualAnalyzer', row)
    color = Ref(material.node, 1)
    raw_crystal = Literal(_RULES.parse('cu------'))
    crystal = _eq(c, material, raw_crystal)
    raw = _eq(c, color, Literal('color:u'))
    filled = c.add('VirtualCrystalGenerator', Literal(_RULES.parse('--CuCuCu')), color)
    safe = _choice(c, ((_cut_cell(c, row), n.not_(crystal)),
                       (_cut_cell(c, filled), n.and_(crystal, n.not_(raw))), (raw_crystal, n.and_(crystal, raw))))
    valid = n.and_(_lt(c, p['index'], p['height']), _lt(c, MINUS_ONE, p['index']))
    return {'label': _gate(c, 'If', safe, valid)}


def release_stage(c, p):
    work = p['work']
    direct = _choose(c, _eq(c, work, _ONE), Literal(3),
                     _choose(c, _eq(c, work, Literal(14)), Literal(8), _ZERO))
    return {'stage': _choose(c, p['suspended'], p['suspended_release'], direct)}


def raised_source(c, p):
    n = CornerProgram(c)
    return {'raised': n.or_(*(n.and_(_eq(c, p['level'], Literal(z)), _eq(c, p['crystal'], Literal(z+1)))
                              for z in (1, 2, 3)))}


def ordinary_source(c, p):
    n = CornerProgram(c)
    below = n_ge(c, p['highest'], p['level'])
    raised = n.and_(below, p['raised'])
    filler = n.and_(below, n.not_(raised), n.or_(_eq(c, p['level'], p['landing']), _eq(c, p['original'], _NONE)))
    red, plain = (Literal(_RULES.parse(row)) for row in ('cr------', 'Cu------'))
    original = _choose(c, raised, p['moved'], _choose(c, filler, red, p['original']))
    # 统一由 corner_base 校验层号。计算板同时输出主柱与填充晶体旁的锚。
    return {'simple_main': original, 'simple_far': _choose(c, filler, red, plain)}


def corner_source(c, p, name, method):
    return {name: call(c, 'column_scan', method, p, above=p['original'])}


def pin_source_select(c, p):
    n = CornerProgram(c)
    level = p['level']
    gap3 = _eq(c, p['crystal'], Literal(3))
    gap4 = _eq(c, p['crystal'], Literal(4))
    first = _eq(c, level, _ZERO)
    second = _eq(c, level, _ONE)
    third = _eq(c, level, Literal(2))
    moved = n.or_(n.and_(gap3, second), n.and_(gap4, third))
    above = n.or_(_lt(c, _ONE, level), n.and_(gap3, _lt(c, _ZERO, level)))
    ground = n.or_(n.and_(gap3, first), n.and_(gap4, second))
    valid = n.and_(_lt(c, MINUS_ONE, level), _lt(c, level, p['highest']))
    return {'source_pick': _gate(c, 'If', _choose(c, moved, _ONE, _choose(c, above, Literal(2),
                                                                         _choose(c, ground, Literal(3), _ZERO))), valid)}


def pin_source_row(c, p):
    n = CornerProgram(c)
    ground = p['ground']
    red = Literal(_RULES.parse('cr------'))
    solid = n.not_(n.or_(_eq(c, ground, _NONE), _eq(c, ground, Literal(_RULES.parse('P-------')))))
    pick = p['source_pick']
    return {'pin_main': indexed(c, pick, (red, p['moved'], p['original'], _choose(c, solid, ground, red)))}


def corner_base(c, p, role):
    n = CornerProgram(c)
    level = p['level']
    valid = n.and_(_lt(c, MINUS_ONE, level), _lt(c, level, Literal(5)),
                   _lt(c, level, p['height']) if role == 'main' else _lt(c, _ZERO, p['height']))
    value = _choose(c, p['suspended'], p[f'pin_{role}'], p[f'simple_{role}'])
    return {role + '_row': _gate(c, 'If', value, valid)}


def dense_row(c, p):
    n = CornerProgram(c)
    role = p['dense_role']
    main = n.and_(_eq(c, role, _ZERO), n.or_(p['suspended'],
                  n.and_(n_ge(c, p['level'], p['pins']), n_ge(c, p['highest'], p['level']))))
    return {'dense_row': _choice(c, ((p['main_row'], main), (p['far_row'], _eq(c, role, _ONE)),
                                     (p['dense_anchor'], _eq(c, role, Literal(2))),
                                     (Literal(_RULES.parse('cr------')), _eq(c, role, Literal(3)))))}


def upper_helper(c, p):
    pin = _choose(c, p['suspended'], _lt(c, p['level'], p['crystal']), p['raised'])
    raw = _choose(c, pin, Literal(_RULES.parse('P-------')), Literal(_RULES.parse('Cu------')))
    helper = _choose(c, p['ccw'], c.add('VirtualRotatorCCW', raw), c.add('VirtualRotator', raw))
    return {'helper': helper}


def upper_layer(c, p):
    n = CornerProgram(c)
    helper, original, level = (p[name] for name in ('helper', 'original', 'level'))
    append = n.and_(_lt(c, p['highest'], level), n.not_(_eq(c, original, _NONE)))
    stacked = _choose(c, p['suspended'], c.add('VirtualStacker', original, helper),
                      c.add('VirtualStacker', helper, original))
    least = _choose(c, p['suspended'], p['landing'], MINUS_ONE)
    valid = n.and_(_lt(c, least, level), _lt(c, level, Literal(5)))
    return {'upper': _gate(c, 'If', _choose(c, append, stacked, helper), valid)}


def append_row(c, p):
    n = CornerProgram(c)
    tail = _gate(c, 'If', p['tail'], n.not_(n.and_(p['optional_top'], _eq(c, p['level'], Literal(4)))))
    return {'append_row': _choose(c, _eq(c, p['kind'], _ONE), p['corner_append'], tail)}


def tail_cell(c, p, q):
    n = CornerProgram(c)
    row = p['tail_original']
    turns = q if q <= 2 else -1
    for _ in range(abs(turns)):
        row = c.add('VirtualRotatorCCW' if turns > 0 else 'VirtualRotator', row)
    material = c.add('VirtualAnalyzer', row)
    noncrystal = n.not_(_eq(c, material, Literal(_RULES.parse('cu------'))))
    allowed = n.and_(n_ge(c, p['level'], p[f'h{q}']), noncrystal)
    cell = _gate(c, 'If', _cut_cell(c, row), allowed)
    for _ in range(abs(turns)):
        cell = c.add('VirtualRotator' if turns > 0 else 'VirtualRotatorCCW', cell)
    return {f'tail_cell{q}': cell}


def tail_half(c, p, q):
    return {f'half{q}': call(c, 'layer_methods', 'append_layer', {}, lower=p[f'tail_cell{q}'],
                            upper=p[f'tail_cell{q+1}'])}


def n_ge(c, left, right):
    return c.add('LogicGateCompare', left, right, config='Ag==')


def dense_fire(c, p):
    n = CornerProgram(c)
    phase = p['phase']
    flush = n.and_(_eq(c, phase, _ZERO), n.not_(_eq(c, p['flush'], _NONE)))
    finish = n.and_(_eq(c, phase, Literal(3)), p['present'], n.not_(_eq(c, p['pending'], _NONE)))
    return {'fire': n.or_(flush, finish)}


def dense_layer_opcode(c, p):
    n = CornerProgram(c)
    used = n.not_(_eq(c, p['dense_row'], _NONE))
    phase = p['phase']
    load = n.and_(used, _eq(c, phase, _ONE))
    stack = n.and_(used, p['present'], _eq(c, phase, Literal(2)))
    return {'layer_opcode': _choice(c, ((Literal(14), load), (Literal(7), stack)))}


def dense_packet(c, p, fields):
    # 待结晶色直接保存在有线寄存器，不经过整数转码。
    bindings = {'row': p['dense_row'], 'assembled': p['present'], 'destination': p['dense_slot'],
                'scratch': p['dense_scratch']}
    names = {name: call(c, 'dense_packet', f'dense_packet_{name}', p, **bindings) for name in fields if name != 'opcode'}
    if 'opcode' in fields:
        assembled = p['present']
        names['opcode'] = _choice(c, ((Literal(10), p['fire']), (p['layer_opcode'], _ONE),
                                      (p['dense_finish'], assembled)))
    return {f'dense_{name}': value for name, value in names.items()}


def release_records(stage, ccw):
    return tuple(corner_release_word(stage, i, ccw, 3, release_handoff_word(i, ccw), 0) or None
                 for i in range(18 if stage == 1 else 5))


def release_words(c, p, stage):
    n = CornerProgram(c)
    active = _eq(c, p['stage'], Literal(stage))
    if stage == 3:
        word = _gate(c, 'If', Literal(6), _lt(c, p['step'], p['pins']))
    else:
        word = _choose(c, p['ccw'], p.get(f'release_ccw{stage}', _NONE), p.get(f'release_cw{stage}', _NONE))
    return {f'release_{stage}': _gate(c, 'If', word, active)}


def join_half(c, p):
    n = CornerProgram(c)
    start = _eq(c, p['step'], _ZERO)
    left, right = (_lt(c, MINUS_ONE, p[name]) for name in ('left', 'right'))
    return {'join_half': _choice(c, ((p['join_pair'], n.and_(left, right)),
                                    (Literal(24), n.and_(start, left, n.not_(right))),
                                    (Literal(34), n.and_(start, right, n.not_(left)))))}


def join_word(c, p):
    n = CornerProgram(c)
    start = _eq(c, p['step'], _ZERO)
    left, right = (_lt(c, MINUS_ONE, p[name]) for name in ('left', 'right'))
    whole = n.and_(_eq(c, p['kind'], Literal(3)), right)
    return {'join_word': _choice(c, ((p['join_half'], _eq(c, p['kind'], Literal(2))),
                                    (_choose(c, left, Literal(13), Literal(33)), n.and_(whole, start)),
                                    (Literal(28), n.and_(whole, left, _eq(c, p['step'], _ONE))),
                                    (Literal(21), n.and_(_eq(c, p['kind'], Literal(5)), start, left))))}


def release_packet(c, p, fields):
    bindings = dict(word=p['release_word'], counterclockwise=p['ccw'], main=p['release_main'],
                    support=p['release_support'], far=Literal(4), upper=Literal(5))
    return {f'release_{name}': call(c, 'corner_release_steps', f'corner_release_{name}', p, **bindings)
            for name in fields}


def join_packet(c, p, fields):
    bindings = dict(word=p['join_word'])
    return {f'join_{name}': call(c, 'pair_join_packet', f'pair_join_{name}', p, **bindings) for name in fields}


def append_packet(c, p, fields):
    bindings = dict(row=p['append_row'], has_lower=p['has_lower'], lower=p['append_lower'], upper=p['append_upper'])
    return {f'append_{name}': call(c, 'append_packet', f'append_packet_{name}', p, **bindings) for name in fields}
