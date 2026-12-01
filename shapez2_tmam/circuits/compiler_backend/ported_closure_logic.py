"""双切向闭包所用的组合门网。高度沿选中切向的列序发布。"""

from pathlib import Path
from types import SimpleNamespace

from ...synthesis import shape_methods
from ...synthesis.physics import Rules
from ..circuit import Circuit, Literal, Ref, constant
from ..compiler_frontend import compile_method
from ..compiler_frontend.pin_source_words import _marker, _rotate
from ..half_circuit import _combine
from .ported_direct_root import _inputs, _invoke
from .ported_half import _STATE, _column_checks
from .ported_layout import _Netlist
from .ported_prefix_scan import _back, _front
from .ported_support_scan import HEIGHTS, LEVELS


_RULES = Rules()
_EMPTY, _PLAIN, _PIN, _CRYSTAL = (Literal(_RULES.parse(part + '------')) for part in ('Cu', 'Ru', 'Su', 'Wu'))


def _gate(circuit, action, *values):
    return circuit.add('LogicGate' + action, *values)


def _eq(circuit, a, b):
    return circuit.add('LogicGateCompare', a, b, config='AQ==')


def _lt(circuit, a, b):
    return circuit.add('LogicGateCompare', a, b, config='BA==')


def _choose(circuit, condition, yes, no):
    a = _gate(circuit, 'If', yes, condition)
    b = _gate(circuit, 'If', no, _gate(circuit, 'Not', condition))
    circuit.aliases.append((a, b))
    return a


def _split(circuit, word):
    lower = circuit.add('VirtualUnstacker', word)
    return lower, Ref(lower.node, 1)


def _model(inputs, make):
    circuit = Circuit()
    ports = _inputs(circuit, inputs)
    return _Netlist.from_circuit(circuit, ports, make(circuit, ports))


def _read_program(module, method):
    path = Path(module.__file__)
    return compile_method(path.read_text(encoding='utf-8'), method, filename=str(path))


def _rows():
    steps = [(_read_program(shape_methods, 'original_row_4' if z == 4 else f'read_bound_row{z}'),
              _read_program(shape_methods, f'remaining_after_row{z}' if z > 1 else 'read_bound_row0_after_row1'))
             for z in (4, 3, 2, 1)]

    def make(c, p):
        remaining = p['target']
        values = {}
        for z, (read, below) in zip((4, 3, 2, 1), steps, strict=True):
            values[f'row{z}'] = _invoke(c, read, remaining)
            remaining = _invoke(c, below, remaining)
        values['row0'] = remaining
        return values
    return _model(('target',), make)


def _word(q, upper):
    levels = (4, 3, 2) if upper else (1, 0)
    fields = tuple(f'row{z}' for z in levels)

    def make(c, p):
        word = p.get('word')
        for key in fields:
            marker = _marker(c, _rotate(c, p[key], q))
            # 每个标记都非空，倒序把当前层放到已读各层的下方。
            word = marker if word is None else c.add('VirtualStacker', marker, word)
        assert word is not None
        return {'word': word}
    return _model(fields if upper else (*fields, 'word'), make)


def _column_height(c, word):
    branches = []
    for level in LEVELS:
        word, marker = _split(c, word)
        branches.append((level, _eq(c, marker, _CRYSTAL)))
    height = Literal(0)
    for level, found in reversed(branches):
        height = _choose(c, found, Literal(level), height)
    return height


def _column_valid(q, z):
    def make(c, p):
        part = c.add('VirtualAnalyzer', _rotate(c, p['row'], q))
        cell = SimpleNamespace(occupied=_gate(c, 'Not', _eq(c, part, Literal(None))),
                               pin=_eq(c, part, Literal(_RULES.parse('P-------'))),
                               crystal=_eq(c, part, Literal(_RULES.parse('cu------'))))
        fields = _column_checks(c, cell, p, z)
        height = {'height': _column_height(c, p['word'])} if z == 0 else {}
        return height | {key: fields[key] for key in _STATE[z]}
    return _model(('row', 'word') if z == 0 else ('row', *_STATE[z-1]), make)


def _order_pair():
    def make(c, p):
        swap = _lt(c, p['right_h'], p['left_h'])
        return {'low': _choose(c, swap, p['right'], p['left']),
                'high': _choose(c, swap, p['left'], p['right']),
                'required': _choose(c, swap, p['right_h'], p['left_h']),
                'ceiling': _choose(c, swap, p['left_h'], p['right_h']),
                'swap': swap,
                'candidate': c.add('ConstantSignal', config=constant(-1)),
                'supported': c.add('ConstantSignal', config=constant(0))}
    return _model(('left', 'right', 'left_h', 'right_h'), make)


_WITNESS_FLAGS = ('seen', 'linked', 'plain', 'left_witness', 'right_witness')


def _seed_material(c, p, ground):
    low, current_low = _split(c, p['low'])
    high, current_high = _split(c, p['high'])
    _, below_low = _split(c, low)
    _, below_high = _split(c, high)
    low_crystal, high_crystal = (_eq(c, x, _CRYSTAL) for x in (current_low, current_high))
    seen_crystal = _gate(c, 'Or', low_crystal, high_crystal)
    linked = _gate(c, 'Or', _gate(c, 'And', low_crystal, _eq(c, below_low, _CRYSTAL)),
                   _gate(c, 'And', high_crystal, _eq(c, below_high, _CRYSTAL)))

    def witness(current, below):
        ordinary = _eq(c, current, _PLAIN)
        has_material = _gate(c, 'Or', ordinary, _eq(c, current, _CRYSTAL))
        if ground:
            return has_material, ordinary
        occupied = _gate(c, 'Not', _eq(c, below, _EMPTY))
        pin = _eq(c, below, _PIN)
        support = _gate(c, 'Or', pin, _gate(c, 'And', occupied, _gate(c, 'Not', linked)))
        return _gate(c, 'And', has_material, support), _gate(c, 'And', ordinary, support)

    witness_low, plain_low = witness(current_low, below_low)
    witness_high, _ = witness(current_high, below_high)
    return {'low': low, 'high': high, 'seen': seen_crystal, 'linked': linked, 'plain': plain_low,
            'left_witness': witness_low, 'right_witness': witness_high}


def _seed_update(c, p, level):
    covered = []
    for witness, bound in (('left_witness', 'required'), ('right_witness', 'ceiling')):
        kept = c.add('LogicGateCompare', p[bound], Literal(level), config='Ag==')
        covered.append(_gate(c, 'And', p[witness], kept))
    supported = _combine(c, 'LogicGateOr', [p['supported'], *covered])
    linked = p['linked']
    needs = _combine(c, 'LogicGateAnd', [p['seen'], _gate(c, 'Not', linked),
                    _gate(c, 'Not', supported), c.add('LogicGateCompare', p['required'], Literal(0), config='Ag==')])
    found = _choose(c, p['plain'], Literal(level), p['candidate'])
    return {'required': _choose(c, needs, found, p['required']),
            'candidate': _choose(c, linked, found, Literal(-1)),
            'supported': _gate(c, 'And', linked, supported)}


def _seed_layer(level):
    def make(c, p):
        material = _seed_material(c, p, level == 1)
        return {key: material[key] for key in ('low', 'high')} | _seed_update(c, p | material, level)
    return _model(('low', 'high', 'required', 'ceiling', 'candidate', 'supported'), make)


def _seed_restore(c, p):
    return {
        'left': _choose(c, p['swap'], p['ceiling'], p['required']),
        'right': _choose(c, p['swap'], p['required'], p['ceiling']),
    }


def _restore_pair():
    return _model(('required', 'ceiling', 'swap'), _seed_restore)


def _pack_half(ground, back):
    program = _read_program(shape_methods, 'pack_prefix_half')
    merge = _read_program(shape_methods, '_merge_stack_corners') if back else None
    inputs = ('row',) if ground else ('row', 'below')

    def make(c, p):
        row, below = p['row'], Literal(None) if ground else p['below']
        if back:
            row = _rotate(c, row, 2)
            if not ground:
                below = _rotate(c, below, 2)
        packed = _invoke(c, program, row, below, Literal(int(ground)))
        if merge is None:
            return {'half': packed}
        return {'packed': _invoke(c, merge, p['front'], _rotate(c, packed, 2))}
    return _model(inputs if merge is None else (*inputs, 'front'), make)


def _support_half(c, row, below, quadrants):
    """用扫描器忽略的 Wu 填空格，合并时四角都有信号。"""
    parts = []
    for q in quadrants:
        part = c.add('VirtualAnalyzer', _rotate(c, row, q))
        empty = _eq(c, part, Literal(None))
        pin = _eq(c, part, Literal(_RULES.parse('P-------')))
        crystal = _eq(c, part, Literal(_RULES.parse('cu------')))
        regular = _gate(c, 'Not', _combine(c, 'LogicGateOr', [empty, pin, crystal]))
        if below is None:
            anchor = regular
            loose = suspended = None
            ignored = _gate(c, 'Or', empty, pin)
        else:
            unsupported = _eq(c, c.add('VirtualAnalyzer', _rotate(c, below, q)), Literal(None))
            supported = _gate(c, 'Not', unsupported)
            anchor = _gate(c, 'And', regular, supported)
            loose = _gate(c, 'And', regular, unsupported)
            suspended = _gate(c, 'And', pin, unsupported)
            ignored = _gate(c, 'Or', empty, _gate(c, 'And', pin, supported))
        choices = zip(('Ru', 'Cu', 'Su', 'Wu', 'P-'), (anchor, loose, suspended, ignored, crystal), strict=True)
        branches = tuple(_gate(c, 'If', Literal(_RULES.rotate(_RULES.parse(code + '------'), q)), flag)
                         for code, flag in choices if flag is not None)
        c.aliases.append(branches)
        parts.append(branches[0])
    return c.add('VirtualStacker', *parts)


def _ground_support():
    def make(c, p):
        _, row = _split(c, p['remaining'])
        halves = tuple(_support_half(c, row, None, qs) for qs in ((0, 1), (2, 3)))
        packed = c.add('VirtualStacker', *halves)
        return {'north': packed, 'south': packed}
    model = _model(('remaining',), make)
    root = model.outputs['north']
    stack = model.gates[next(iter(model.writers[root]))]
    corners = []
    for part in stack.inputs:
        assert isinstance(part, Ref)
        half = model.gates[next(iter(model.writers[model.nets[part]]))]
        for corner in half.inputs:
            assert isinstance(corner, Ref)
            corners.append(model.nets[corner])
    model.lane_nets = (*corners, root)
    return model


def _bounded_row(c, remaining, level):
    """只在余形到达当前原层时拆顶，空中间层留下空行。"""
    if level == 1:
        _, row = _split(c, remaining)
        return remaining, row
    dense = c.add('VirtualCrystalGenerator', remaining, Literal('color:r'))
    for _ in range(level - 1):
        dense, _ = _split(c, dense)
    lower, row = _split(c, remaining)
    return _choose(c, dense, lower, remaining), _gate(c, 'If', row, dense)


def _support_encoders(level):
    def read(c, p):
        remaining, row = _bounded_row(c, p['remaining'], level)
        below = _bounded_row(c, remaining, level - 1)[1] if level > 1 else None
        front = _support_half(c, row, below, (0, 1))
        return {'row': row, 'front': front} | ({'below': below, 'remaining': remaining} if level > 1 else {})

    def pack(c, p):
        back = _support_half(c, p['row'], p.get('below'), (2, 3))
        packed = c.add('VirtualStacker', p['front'], back)
        return {'north': packed, 'south': packed} | ({'remaining': p['remaining']} if level > 1 else {})

    fields = ('row', 'front', 'below', 'remaining') if level > 1 else ('row', 'front')
    source, sink = _model(('remaining',), read), _model(fields, pack)
    for model, output in ((source, 'front'), (sink, 'north')):
        root = model.outputs[output]
        if output == 'north':
            back = model.gates[next(iter(model.writers[root]))].inputs[1]
            assert isinstance(back, Ref)
            root = model.nets[back]
        stack = model.gates[next(iter(model.writers[root]))]
        left, right = stack.inputs
        assert isinstance(left, Ref) and isinstance(right, Ref)
        model.lane_nets = (model.nets[left], model.nets[right], model.outputs[output])
    return source, sink


def _target_column_reader(level, *, from_rows=False):
    def make(c, p):
        lower, row = (None, p['row']) if from_rows else _bounded_row(c, p['remaining'], level)
        mark = _marker(c, row)
        at_level = _choose(c, _eq(c, mark, _CRYSTAL), Literal(level), Literal(0))
        if level == 5:
            word, height = mark, at_level
        else:
            word = c.add('VirtualStacker', mark, p['word'])
            height = _choose(c, p['height'], p['height'], at_level)
        return {'mark': mark, 'word': word, 'height': height} | ({'remaining': lower} if level > 1 and not from_rows else {})
    source = 'row' if from_rows else 'remaining'
    return _model((source,) if level == 5 else (source, 'word', 'height'), make)


def _material_column_layer(z):
    def make(c, p):
        mark = p['mark']
        crystal = _eq(c, mark, _CRYSTAL)
        cell = SimpleNamespace(occupied=c.add('LogicGateCompare', mark, _EMPTY, config='Bg=='),
                               crystal=crystal, pin=_eq(c, mark, _PIN))
        check = _column_checks(c, cell, p, z)
        return {name: check[name] for name in _STATE[z]}
    previous = _STATE[z - 1] if z else ()
    return _model(('mark', *previous), make)


# 空目标没有追加格，超出五层的高度经扫描原样传至选切。
_EMPTY_HEIGHT = 6


def _select(*, encoded_presence=False):
    def make(c, p):
        if encoded_presence:
            present = _gate(c, 'Not', _eq(c, p['c0h0'], Literal(_EMPTY_HEIGHT)))
            enabled = present
        else:
            present = _gate(c, 'Not', _eq(c, p['target'], Literal(None)))
            enabled = _gate(c, 'And', present, p['columns_ok'])
        heights = [[p[f'c{cut}h{q}'] for q in range(4)] for cut in range(2)]
        valid = [_combine(c, 'LogicGateAnd', [_gate(c, 'Not', _lt(c, h, Literal(0))) for h in fields])
                 for fields in heights]
        first = _gate(c, 'And', enabled, valid[0])
        second = _combine(c, 'LogicGateAnd', [enabled, _gate(c, 'Not', valid[0]), valid[1]])
        chosen = _gate(c, 'Or', first, second)
        outputs = {'chosen': chosen, 'exhausted': _gate(c, 'And', present, _gate(c, 'Not', chosen)),
                   'alternate': second}
        for name, a, b in zip(HEIGHTS, *heights, strict=True):
            on_first = _gate(c, 'If', a, first)
            on_second = _gate(c, 'If', b, second)
            c.aliases.append((on_first, on_second))
            outputs[name] = on_first
        return outputs
    guards = () if encoded_presence else ('target', 'columns_ok')
    return _model((*guards, *(f'c{cut}{h}' for cut in range(2) for h in HEIGHTS)), make)


def stages():
    """各段都只读取已生成的值，借用的原料行在两种切向间共用。"""
    parts = []

    def add(name, model, inbound=None, outbound=None):
        parts.append((name, model, inbound or {}, outbound or {}))

    add('rows', _rows())
    for q in range(4):
        w = f'word{q}'
        add(f'{w}_upper', _word(q, True), outbound={'word': w})
        add(w, _word(q, False), {'word': w}, {'word': w})
        for z in range(5):
            inputs = {'row': f'row{z}', 'word': w} if z == 0 else {'row': f'row{z}'}
            outputs = {'height': f'base{q}'} if z == 0 else {'admissible': f'a{q}'} if z == 4 else None
            add(f'column{q}_{z}', _column_valid(q, z), inputs, outputs)
    checks = tuple(f'a{q}' for q in range(4))
    add('column_check', _model(checks, lambda c, p: {'columns_ok': _combine(c, 'LogicGateAnd', list(p.values()))}))
    for z in reversed(range(5)):
        args = {'row': f'row{z}', 'below': f'row{z-1}'}
        add(f'front{z}', _pack_half(z == 0, False), args, {'half': 'front'})
        add(f'back{z}', _pack_half(z == 0, True), args, {'packed': f'packed{z}'})

    for cut in range(2):
        heights = {h: f'c{cut}{h}' for h in HEIGHTS}
        for side in (0, 2):
            lead, mate = ((cut + side) % 4, (cut + side + 1) % 4)
            name = f'cut{cut}_{side}'
            add(f'{name}_order', _order_pair(), {'left': f'word{lead}', 'right': f'word{mate}',
                                                'left_h': f'base{lead}', 'right_h': f'base{mate}'})
            for level in LEVELS:
                add(f'{name}_seed{level}', _seed_layer(level))
            add(f'{name}_restore', _restore_pair(), outbound={'left': heights[HEIGHTS[side]],
                                                            'right': heights[HEIGHTS[side+1]]})
    for cut in range(2):
        heights = {h: f'c{cut}{h}' for h in HEIGHTS}
        for level in LEVELS:
            row = f'packed{level-1}'
            add(f'cut{cut}_front{level}', _front(level, alternate=bool(cut)), {'row': row, **heights}, heights)
            add(f'cut{cut}_back{level}', _back(level), heights, heights)
    add('select', _select())
    return parts
