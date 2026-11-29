"""有线顶针前态低四行及第五层顶盖。"""

import argparse
from itertools import product
from pathlib import Path

from ...synthesis.column_rules import column_admissible
from ...synthesis.physics import Rules
from ..circuit import Literal, Ref
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_closure_logic import (
    _CRYSTAL, _EMPTY, _PIN, _PLAIN, _choose, _eq, _gate, _lt, _model, _rotate, _split,
)
from .ported_floor_overlay import wire_in_place
from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_kg_support import _occupied, _place
from .ported_layout import Notch
from .ported_replay import BatchReplay
from .ported_s_readout import _combine_halves

_RULES = Rules()
_NONE = Literal(None)
_PIN_CELL = Literal(_RULES.parse('P-------'))
_CRYSTAL_CELL = Literal(_RULES.parse('cu------'))
_RED = Literal('color:r')
_SEED = Literal(_RULES.parse('P-CuCuCu'))
_ROWS = range(5)
_COLS = range(4)
_PAIR = {'pair': (9, 0), 'half': (10, 0)}
_WORDS = {'npc': (8, 0), 'forced': (9, 0), 'col': (10, 0)}
_CAP = {'mask': (8, 0), 'template': (11, 0), 'valid': (8, 1)}
_LANES = ((4, 0), (8, 1), (11, 2), (13, 0))
_STRAIGHT = ((3, 0), (6, 1), (9, 0), (12, 1))


def _push(c, cell, previous):
    """倒序读取时把当前单格放在已读取部分之下。"""
    stacked = c.add('VirtualStacker', cell, previous)
    branches = (_gate(c, 'If', stacked, _occupied(c, previous)),
                _gate(c, 'If', cell, _eq(c, previous, _NONE)),
                _gate(c, 'If', previous, _eq(c, cell, _NONE)))
    c.aliases.append(branches)
    return branches[0]


def _target(level, last, top_notice: str | None = 'crystal'):
    names = ('row', 'col') if level == 4 else ('row', *_WORDS)

    def collect(c, p):
        analyzer = c.add('VirtualAnalyzer', p['row'])
        color = Ref(analyzer.node, 1)
        n = CornerProgram(c)
        pin = _eq(c, analyzer, _PIN_CELL)
        crystal = _eq(c, analyzer, _CRYSTAL_CELL)
        ordinary = n.not_(n.or_(_eq(c, analyzer, _NONE), pin, crystal))
        colored = c.add('VirtualPainter', analyzer, color)
        parts = [_gate(c, 'If', colored, ordinary)]
        if level:
            parts.append(_gate(c, 'If', _PIN_CELL, pin))
            c.aliases.append(tuple(parts))
        npc = parts[0] if level == 4 else _push(c, parts[0], p['npc'])
        # 每个目标原层位使用一个非空标记。针表示该位没有保留晶体。
        forced = p.get('forced')
        if level:
            marker = _choose(c, crystal, c.add('VirtualPainter', _EMPTY, color), _PIN_CELL)
            forced = marker if level == 4 else c.add('VirtualStacker', marker, p['forced'])
        out = {'npc': npc, 'forced': forced, 'col': p['col']}
        if level == 4 and top_notice:
            out[top_notice] = crystal if top_notice == 'crystal' else p['row']
        if not last:
            out['row'] = _rotate(c, p['row'], 1)
        return out
    return _model(names, collect)


def _merge_cell(c, p, q, cell, output):
    if q in (0, 2):
        return {'pair': _rotate(c, cell, 1)} | ({'half': p['half']} if q == 2 else {})
    joined = c.add('VirtualRotator', _combine_halves(c, cell, p['pair']))
    if q == 1:
        return {'half': joined}
    return {output: _combine_halves(c, p['half'], _rotate(c, joined, 2))}


def _join_names(q):
    return (('pair',) if q % 2 else ()) + (('half',) if q >= 2 else ())


def _source(q, bottom):
    def construct(c, p):
        rest, kind = _split(c, p['col'])
        pending, label = _split(c, p['npc'])
        colors, marker = _split(c, p['forced'])
        color = Ref(c.add('VirtualAnalyzer', marker).node, 1)
        color = _choose(c, _eq(c, color, _NONE), _RED, color)
        high = c.add('VirtualCrystalGenerator', _SEED, color)
        cut = c.add('VirtualHalfCutter', high)
        cut = c.add('VirtualHalfCutter', c.add('VirtualRotator', cut))
        crystal = _rotate(c, cut, 1)
        is_plain, is_pin, is_crystal = (_eq(c, kind, item) for item in (_PLAIN, _PIN, _CRYSTAL))
        branches = (_gate(c, 'If', label, is_plain), _gate(c, 'If', _PIN_CELL, is_pin),
                    _gate(c, 'If', crystal, is_crystal))
        c.aliases.append(branches)
        output = {'cell': branches[0]} | {name: p[name] for name in _join_names(q)} if q == 3 else (
            _merge_cell(c, p, q, branches[0], 'source'))
        if not bottom:
            keep = _gate(c, 'Or', is_plain, is_pin)
            output |= {'col': rest, 'npc': _choose(c, keep, pending, p['npc']), 'forced': colors}
        return output
    return _model((*_WORDS, *_join_names(q)), construct)


def _parameters(high):
    def decode(c, p):
        n = CornerProgram(c)
        mask = p['mask']
        branches = [_gate(c, 'If', Literal(_RULES.parse(''.join('Ru' if bits & 1 << q else 'Cu' for q in _COLS))),
                          _eq(c, mask, Literal(bits))) for bits in (range(8, 16) if high else range(8))]
        if high:
            branches.append(_gate(c, 'If', p['lower'], _lt(c, mask, Literal(8))))
            c.aliases.append(tuple(branches))
            return {'mask': _gate(c, 'If', branches[0], p['valid']), 'template': p['template']}
        mode = p['mode']
        template = _eq(c, mode, Literal(1))
        valid = n.and_(n.or_(template, _eq(c, mode, Literal(0))), _lt(c, Literal(-1), mask),
                       _lt(c, mask, Literal(16)))
        c.aliases.append(tuple(branches))
        return {'mask': mask, 'lower': branches[0], 'template': template, 'valid': valid}
    return _model(('mask', 'lower', 'template', 'valid') if high else ('mask', 'mode'), decode)


def _cap_domains():
    pairs = tuple(product(range(4), repeat=2))
    domains = {}
    for first, second in pairs:
        upper = tuple((third, fourth) for third, fourth in pairs
                      if column_admissible(first, second, third, fourth, 3))
        bottom = first, second
        if upper:
            domains.setdefault(upper, []).append(bottom)
    return tuple(domains.items())


def _pair_literal(pair):
    return Literal(_RULES.parse(':'.join('CRSW'[kind] + 'u------' for kind in pair)))


def _cap_low(domains):
    def classify(c, p):
        lower, top = _split(c, p['col'])
        lower, third = _split(c, lower)
        n = CornerProgram(c)
        branches = tuple(_gate(c, 'If', Literal(code), n.or_(
            *(_eq(c, lower, _pair_literal(pair)) for pair in bottoms)))
            for code, (_, bottoms) in enumerate(domains))
        c.aliases.append(branches)
        return {'upper': c.add('VirtualStacker', third, top), 'code': branches[0],
                'member': p['member'], 'col': p['col']}
    return _model(('col', 'member'), classify)


def _cap_high(complete, carry=False):
    def classify(c, p):
        lower, top = _split(c, p['upper'])
        _, third = _split(c, lower)
        n = CornerProgram(c)
        both, either, neg = n.and_, n.or_, n.not_
        e2 = _eq(c, third, _EMPTY)
        e3, c3 = (_eq(c, top, kind) for kind in (_EMPTY, _CRYSTAL))
        code = p['code']
        if complete:
            extra = either(both(e2, either(e3, c3), _eq(c, code, Literal(1))),
                           both(_eq(c, third, _PIN), neg(e3), _eq(c, code, Literal(3))))
            return {'can_crystal': both(either(p['basic'], extra), _occupied(c, code)), 'can_pin': neg(e3),
                    'member': p['member'], 'col': p['col']} | ({n: p[n] for n in ('mask', 'template')} if carry else {})
        n2, c2 = (_eq(c, third, kind) for kind in (_PLAIN, _CRYSTAL))
        n3 = _eq(c, top, _PLAIN)
        thin, solid = (_eq(c, code, Literal(i)) for i in (0, 2))
        top_solid = either(n3, c3)
        basic = either(both(n2, top_solid), both(c2, top_solid, neg(thin)),
                       both(either(both(e2, n3), both(n2, e3)), neg(solid)))
        return p | {'basic': basic}
    inputs = ('col', 'member', 'upper', 'code') + (('basic',) if complete else ())
    return _model(inputs + (('mask', 'template') if carry else ()), classify)


def _cover(q):
    def verify(c, p):
        n = CornerProgram(c)
        mask = _eq(c, c.add('VirtualAnalyzer', p['mask']), _PLAIN)
        crystal = p['crystal'] if q == 0 else _eq(c, c.add('VirtualAnalyzer', p['cap_row4']), _CRYSTAL_CELL)
        allowed = n.and_(p['can_crystal'], n.not_(crystal))
        zero, one = Literal(0), Literal(1)
        member = p['member']
        ordinary = n.or_(p['template'], _eq(c, member, one))
        needle = n.and_(n.not_(p['template']), _eq(c, member, Literal(2)))
        member_ok = n.or_(ordinary, _eq(c, member, zero), n.and_(needle, p['can_pin']))
        enabled = _occupied(c, p['mask']) if q == 0 else p['valid']
        valid = n.and_(enabled, _choose(c, mask, allowed, member_ok))
        branches = (_gate(c, 'If', Literal(_RULES.parse('cr------')), mask),
                    _gate(c, 'If', _EMPTY, n.and_(n.not_(mask), ordinary)),
                    _gate(c, 'If', _PIN_CELL, n.and_(n.not_(mask), needle)))
        c.aliases.append(branches)
        if q == 3:
            return {'cell': branches[0], 'valid': valid, 'col': p['col']} | {n: p[n] for n in _join_names(q)}
        result = _merge_cell(c, p, q, branches[0], 'cap4')
        prefix = {} if q == 0 else {'cap_row4': _rotate(c, p['cap_row4'], 1)}
        return result | prefix | {'col': p['col'], 'mask': _rotate(c, p['mask'], 1),
                                  'template': p['template'], 'valid': valid}
    fields = ('mask', 'template', 'valid') if q else ('mask', 'template')
    top = 'crystal' if q == 0 else 'cap_row4'
    return _model(('col', top, 'member', 'can_crystal', 'can_pin', *fields, *_join_names(q)), verify)


def _north(names):
    return {n: Notch(x, 2, z, 'N') for n, (x, z) in names.items()}


def _south(names):
    return {n: Notch(x, 17, z, 'S') for n, (x, z) in names.items()}


def _place_model(model, ins, outs, width, *, stride=2, front=2, lanes=_LANES, aligned=False, limit=2):
    model.lane_nets = tuple(model.outputs.values())[:limit]
    try:
        return _place(model, {name: ins[name] for name in model.inputs},
                      {name: outs[name] for name in model.outputs}, width=width, lanes=lanes, stride=stride, front=front,
                      aligned=aligned, budget=750)
    except ValueError as error:
        raise ValueError(f'{width} 格板 {tuple(model.inputs)} → {tuple(model.outputs)}：{error}') from error


def _templates():
    target = {}
    scan_options = {
        (False, 4): (1, 2, _STRAIGHT, False, 2), (True, 4): (1, 2, _STRAIGHT, False, 2),
        (False, 3): (1, 3, _LANES, False, 4), (True, 3): (2, 3, _LANES, False, 2),
        (False, 0): (2, 2, _LANES, True, 2), (True, 0): (1, 1, _LANES, False, 0),
    }
    for level, q in ((3, 0), (3, 3), (0, 0), (0, 3), (4, 0), (4, 1), (4, 2), (4, 3)):
        last = q == 3
        ins = _north(_WORDS) | {'row': (8, 0)}
        outs = _south(_WORDS) | {'row': (8, 0)} | _north({'crystal': (11, 0), 'cap_row4': (11, 0)})
        if last and level == 4:
            ins |= _north({'col': (9, 0)})
        stride, front, lanes, aligned, limit = scan_options[last, level]
        top_notice = ('crystal', 'cap_row4', None, None)[q]
        if q == 1:
            limit = 0
        target[level, q] = _place_model(_target(level, last, top_notice), ins, outs, 1, stride=stride,
                                        front=front, lanes=lanes, aligned=aligned, limit=limit)
    source = {}
    for q in _COLS:
        for bottom in (False, True):
            ins = _north(_WORDS) | _PAIR
            outs = _south(_WORDS) | _PAIR | {'cell': (8, 0)}
            w = 1
            stride, front, lanes, aligned, limit = (2, 3, _LANES, False, 2)
            if q == 0:
                stride, front, lanes = (1, 2, _STRAIGHT) if bottom else (1, 1, _LANES)
            if q in (1, 2) and not bottom:
                stride, front, aligned, limit = 1, 1, True, 0
            if q == 3 and not bottom:
                front, aligned = 2, True
            source[q, bottom] = _place_model(_source(q, bottom), ins, outs, w, stride=stride, front=front,
                                              lanes=lanes, aligned=aligned, limit=limit)
    join = _model(('cell', *_join_names(3)), lambda c, p: _merge_cell(c, p, 3, p['cell'], 'source'))
    merge = _place_model(join, {'cell': (8, 0)} | _PAIR, {'source': (9, 0)}, 1, stride=2, front=3, limit=0)
    cap_pads = {'col': (10, 0), 'member': (8, 0), 'can_crystal': (8, 1), 'can_pin': (9, 1)}
    check_seam = {'col': (10, 0), 'member': (8, 0), 'upper': (8, 1), 'code': (9, 1)}
    domains = _cap_domains()
    def vertical(model, ins, outs, stride, front, limit=2, aligned=False):
        return orient(_place_model(model, {n: (19-x, z) for n, (x, z) in ins.items()},
                                   {n: (19-x, z) for n, (x, z) in outs.items()}, 1,
                                   stride=stride, front=front, limit=limit, aligned=aligned), 1)

    low = vertical(_cap_low(domains), {'member': (8, 0), 'col': (10, 0)}, check_seam, 2, 3)
    high_seam = check_seam | {'basic': (10, 1)}
    high = vertical(_cap_high(False), check_seam, high_seam, 2, 3)
    cap_bridge = {'mask': (8, 2), 'template': (10, 2)}
    checks = []
    for q in (0, 1, 2):
        if q < 2:
            ports_in = {name: (19 - x, z) for name, (x, z) in high_seam.items()} | _north(cap_bridge)
            ports_out = {name: (19 - x, z) for name, (x, z) in cap_pads.items()}
            ports_out |= ({'mask': (9, 1), 'template': (8, 1)} if q == 0 else _south(cap_bridge))
            finish = orient(_place_model(_cap_high(True, True), ports_in, ports_out, 1, stride=1,
                                         front=2 if q == 0 else 1, limit=2 if q == 0 else 0,
                                         lanes=_STRAIGHT if q == 0 else _LANES, aligned=q == 1), 1)
        else:
            finish = vertical(_cap_high(True), high_seam, cap_pads, 1, 3, limit=0, aligned=True)
        check = join_components({'low': (*low, (0, 0)), 'high': (*high, (0, 1)), 'finish': (*finish, (0, 2))},
                                [('low', name, 'high', name) for name in check_seam]
                                + [('high', name, 'finish', name) for name in high_seam])
        for side in ('inputs', 'outputs'):
            check[1][side] = {name.split('_', 1)[1]: p for name, p in check[1][side].items()}
        checks.append(check)
    cap_merge = {'cell': (8, 0), 'valid': (8, 1), 'pair': (9, 0), 'half': (10, 1)}
    covers = {}
    cover_routes = ((1, 1, _LANES, True, 4), (1, 2, _LANES, False, 0),
                    (1, 1, _LANES, True, 4), (1, 1, _STRAIGHT, False, 0))
    for q in _COLS:
        ins = _CAP | _PAIR | _north(cap_pads) | _south({'crystal': (11, 0), 'cap_row4': (11, 0)})
        if q >= 2:
            ins['cap_row4'] = (10, 2)
        if q == 0:
            ins |= _north({'mask': (10, 1), 'template': (11, 1)})
        outs = _CAP | _PAIR | _south({'col': (8, 1) if q == 2 else (10, 0)}) | {'cell': (8, 0), 'cap_row4': (10, 2)}
        if q == 3:
            outs |= _south(cap_merge)
        w = 2 if q == 1 else 1
        stride, front, lanes, aligned, limit = cover_routes[q]
        covers[q] = _place_model(_cover(q), ins, outs, w, stride=stride, front=front, lanes=lanes,
                                 aligned=aligned, limit=limit)

    def cap_result(c, p):
        row = _merge_cell(c, p, 3, p['cell'], 'cap4')['cap4']
        return {'cap4': _gate(c, 'If', row, p['valid']), 'cap_valid': p['valid']}

    settle = _place_model(_model(('cell', 'valid', *_join_names(3)), cap_result),
                          _north(cap_merge),
                          {'cap4': (8, 0), 'cap_valid': (9, 0)}, 1, stride=2, front=3)
    return target, source, covers, merge, checks, settle, cap_bridge


def build():
    """逐列准备原色序列，逐层拼合来源，五层同时输出。"""
    target, source, covers, merge, checks, settle, cap_bridge = _templates()
    params_out = _south(cap_bridge)
    seam = _CAP | {'lower': (10, 0)}
    lower = orient(_place_model(_parameters(False), {'mask': (8, 0), 'mode': (9, 0)}, seam,
                                1, stride=1, front=2, lanes=_STRAIGHT), 1)
    upper = orient(_place_model(_parameters(True), seam, params_out, 1, stride=1, front=4, limit=0), 1)
    components = {'parameters': (*lower, (2, -2)), 'upper': (*upper, (2, -1)), 'cap': (*settle, (4, 1))}
    links = [('parameters', name, 'upper', name) for name in seam]
    for origin, sink in (('upper', 'check1'), ('check1', 'check0'), ('check0', 'cover0')):
        links.extend((origin, name, sink, name) for name in cap_bridge)
    links.extend(('cover3', name, 'cap', name) for name in ('cell', 'valid', *_join_names(3)))
    for q, x in enumerate((0, 1, 3, 4)):
        prefix = f'target{q}'
        cap = f'cover{q}'
        check_name = f'check{q}'
        components[cap] = (*covers[q], (x, 0))
        check_bp, check_report = checks[min(q, 2)]
        inputs = {f'{name}{q}' if name in ('col', 'member') else name: p
                  for name, p in check_report['inputs'].items()}
        components[check_name] = (check_bp, dict(check_report, inputs=inputs), (x, -3))
        links.extend((check_name, name, cap, name) for name in ('col', 'member', 'can_crystal', 'can_pin'))
        links.append((cap, 'col', f'{prefix}z4', 'col'))
        if q < 2:
            top = 'crystal' if q == 0 else 'cap_row4'
            links.append((f'{prefix}z4', top, cap, top))
        else:
            links.append((f'cover{q - 1}', 'cap_row4', cap, 'cap_row4'))
        if q:
            links.extend((f'cover{q-1}', name, cap, name) for name in (*_CAP, *_join_names(q)))
        for z in reversed(_ROWS):
            name = f'{prefix}z{z}'
            bp, report = target[z if z in (0, 4) else 3, q if z == 4 or q == 3 else 0]
            if q == 0:
                report = dict(report, inputs={f'target{z}' if field == 'row' else field: p
                                              for field, p in report['inputs'].items()})
            components[name] = (bp, report, (q, 5 - z))
            if q:
                links.append((f'target{q-1}z{z}', 'row', name, 'row'))
            if z < 4:
                links.extend((f'{prefix}z{z+1}', field, name, field) for field in _WORDS)
        for z in range(3, -1, -1):
            name = f'source{q}z{z}'
            components[name] = (*source[q, z == 0], (q, 9 - z))
            before = f'{prefix}z0' if z == 3 else f'source{q}z{z+1}'
            links.extend((before, field, name, field) for field in _WORDS)
            if q:
                links.extend((f'source{q-1}z{z}', field, name, field) for field in _join_names(q))
            if q == 3:
                bp, report = merge
                components[f'merge{z}'] = (bp, dict(report, outputs={f'source{z}': report['outputs']['source']}),
                                           (q + 1, 9 - z))
                links.extend((name, field, f'merge{z}', field) for field in ('cell', *_join_names(q)))
    nets = {}
    for a, signal, b, port in links:
        nets.setdefault((a, signal), []).append((b, port))
    bp, report = wire_in_place(components, nets, {}, (0, -3, 5, 10), blank_cost=12, existing_docks=True)
    report.update(component='pin-source-rows-wired', dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成有线顶针前态行构造器')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
