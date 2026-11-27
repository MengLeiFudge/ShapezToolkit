"""四象限五层 S 前态的前馈追加许可。"""

import argparse
from copy import deepcopy
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Literal
from . import _write_blueprint
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _eq, _gate, _model, _rotate
from .ported_join import join_components
from .ported_layout import Notch, _layout
from .ported_replay import BatchReplay

_RULES = Rules()
_PIN = Literal(_RULES.parse('P-------'))
_CRYSTAL = Literal(_RULES.parse('cu------'))
_EMPTY = Literal(None)
_SHAPES = ('row', 'candidate', 'below')
_CHECKS = tuple(f'{name}{q}' for q in range(4) for name in ('loose', 'anchor')) + ('bad01', 'bad23')
_MIDDLE = (*_SHAPES, 'loose0', 'anchor0', 'loose1', 'anchor1', 'bad01')


def _state(c, cell, source, lower):
    crystal = _eq(c, cell, _CRYSTAL)
    absent = _eq(c, source, _EMPTY)
    has_cell = c.add('LogicGateCompare', cell, _EMPTY, config='Bg==')
    pin = _eq(c, cell, _PIN)
    gap = _eq(c, lower, _EMPTY)
    added = _gate(c, 'And', has_cell, absent)
    ordinary = _gate(c, 'And', added, _gate(c, 'Not', _gate(c, 'Or', crystal, pin)))
    loose = _gate(c, 'And', ordinary, gap)
    anchor = _gate(c, 'And', ordinary, _gate(c, 'Not', gap))
    missing_crystal = _gate(c, 'And', crystal, c.add('LogicGateCompare', source, _CRYSTAL, config='Bg=='))
    floating_pin = _gate(c, 'And', _gate(c, 'And', added, pin), gap)
    return loose, anchor, _gate(c, 'Or', missing_crystal, floating_pin)


def _half(back):
    def classify(c, p):
        bases = tuple(p[key] for key in _SHAPES)
        sides = tuple(_rotate(c, value, 1) for value in bases)
        lo, hi = (_state(c, *(c.add('VirtualAnalyzer', value) for value in parts)) for parts in (bases, sides))
        q = 2 if back else 0
        filtered = {f'loose{q}': lo[0], f'anchor{q}': lo[1], f'loose{q+1}': hi[0], f'anchor{q+1}': hi[1],
                    f'bad{q}{q+1}': _gate(c, 'Or', lo[2], hi[2])}
        if back:
            return {name: p[name] for name in _MIDDLE if name not in _SHAPES} | filtered
        rotated = {key: _rotate(c, value, 1) for key, value in zip(_SHAPES, sides, strict=True)}
        return rotated | filtered | {'target': p['row']}
    model = _model(_MIDDLE if back else _SHAPES, classify)
    q = 2 if back else 0
    model.lane_nets = tuple(model.outputs[f'{field}{i}'] for i in (q, q + 1) for field in ('loose', 'anchor'))
    return model


def _verdict():
    def check(c, p):
        anchor, loose = ([_gate(c, 'Or', p[f'{kind}{i}'], p[f'{kind}{i+2}']) for i in range(2)]
                         for kind in ('anchor', 'loose'))
        joined = _gate(c, 'And', *(_gate(c, 'Or', a, b) for a, b in zip(anchor, loose, strict=True)))
        supported = _gate(c, 'And', joined, _gate(c, 'Or', *anchor))
        unanchored = _gate(c, 'And', _gate(c, 'Or', *loose), _gate(c, 'Not', supported))
        bad = _gate(c, 'Or', unanchored, _gate(c, 'Or', p['bad01'], p['bad23']))
        return {'accepted': _gate(c, 'And', p['previous'], _gate(c, 'Not', bad))}
    model = _model((*_CHECKS, 'previous'), check)
    model.lane_nets = model.parallel_frontier(tuple(model.outputs.values()))
    return model


def _ground(back):
    def check(c, p):
        flags = []
        for q in (0, 1):
            a, b = (c.add('VirtualAnalyzer', _rotate(c, p[key], q)) for key in ('row', 'candidate'))
            flags.append(_gate(c, 'And', _eq(c, a, _CRYSTAL), c.add('LogicGateCompare', b, _CRYSTAL, config='Bg==')))
        bad = _gate(c, 'Or', *flags)
        if back:
            return {'accepted': _gate(c, 'Not', _gate(c, 'Or', p['bad'], bad))}
        return {'bad': bad, **{name: _rotate(c, p[name], 2) for name in ('row', 'candidate')}}
    return _model(('row', 'candidate', 'bad') if back else ('row', 'candidate'), check)


def _edge(names, right, side):
    order = ('loose0', 'anchor0', 'loose1', 'anchor1', 'bad01', 'row', 'candidate', 'below',
             'loose2', 'anchor2', 'loose3', 'anchor3', 'bad23')
    if names == _CHECKS:
        order = (*order[:5], *order[8:])
    return {name: Notch(right, 8 + i % 4, i // 4, side) for i, name in enumerate(order) if name in names}


def _parts(role):
    if role in ('front', 'back'):
        m = _half(role == 'back')
        if role != 'back':
            ins = {'row': Notch(2, 9, 0, 'W'), 'candidate': Notch(2, 10, 0, 'W'), 'below': Notch(8, 2, 0, 'N')}
            outs = _edge(_MIDDLE, 37, 'E')
            outs['target'] = Notch(8, 17, 0, 'S')
        else:
            ins, outs = _edge(_MIDDLE, 2, 'W'), _edge(_CHECKS, 37, 'E')
        return m, 'Foundation_1x2', ins, outs
    if role in ('ground_left', 'ground_right'):
        back = role == 'ground_right'
        seam = {'row': (8, 0), 'candidate': (9, 1), 'bad': (10, 0)}
        west = {name: Notch(2, y, z, 'W') for name, (y, z) in seam.items()}
        east = {name: Notch(17, y, z, 'E') for name, (y, z) in seam.items()}
        if not back:
            west = {'row': west['row'], 'candidate': Notch(9, 2, 0, 'N')}
        return _ground(back), 'Foundation_1x1', west, {'accepted': Notch(8, 17, 1, 'S')} if back else east
    top = role == 'top'
    return _verdict(), 'Foundation_1x1', _edge(_CHECKS, 2, 'W') | {'previous': Notch(8, 2, 1, 'N')}, {
        'accepted': Notch(17, 8, 0, 'E') if top else Notch(8, 17, 1, 'S')}


def _port_table(bp, layout):
    return bp, {side: {name: (0, port) for name, port in layout[side].items()} for side in ('inputs', 'outputs')}


def _place(role):
    model, kind, ins, outs = _parts(role)
    profile, stride, front, align = {
        'front': (((3, 0), (5, 1), (9, 0), (11, 1)), 2, 2, False),
        'back': (((3, 0), (5, 1), (9, 0), (11, 1)), 2, 2, False),
        'regular': (((3, 0), (5, 1), (9, 0)), 2, 1, True),
        'top': (((3, 0), (5, 1), (9, 0)), 2, 1, True),
        'ground_left': (((3, 0), (8, 1), (11, 2)), 2, 2, True),
        'ground_right': (((7, 0),), 2, 2, True),
    }[role]
    bp, layout = _layout(model, model.units(), kind, 0, stride, profile, ins, outs,
                         front=front, align_columns=align, route_budget=1200 if role == 'back' else 700)
    return _port_table(bp, layout)


def build():
    """接五行原色目标 / 前态，输出整数 0 或 1。"""
    templates = {role: _place(role) for role in ('front', 'back', 'regular', 'top', 'ground_left', 'ground_right')}
    # 顶层不再给下一层提供原色，复用相同实体模板并取消这一外口。
    top_bp, top_ports = deepcopy(templates['front'])
    _, unused = top_ports['outputs'].pop('target')
    entries = top_bp['BP']['Entries'][0]['B']['Entries']
    entries[:] = [e for e in entries if (e['X'], e['Y'], e.get('L', 0)) != (unused['X'], unused['Y'], unused['L'])]
    templates['front_top'] = top_bp, top_ports
    fork_in = {'row': Notch(2, 8, 0, 'W')}
    through = {'east': Notch(17, 8, 0, 'E')}
    fork_out = through | {'below': Notch(8, 17, 0, 'S')}
    fork = _port_table(*_wire_corridor('Foundation_1x1', dict.fromkeys(fork_out, 'row'), fork_in, fork_out))
    wire = _port_table(*_wire_corridor('Foundation_1x1', {'east': 'row'}, fork_in, through))
    components = {'fork': (*fork, (0, 0)), 'wire1': (*wire, (1, 0)), 'wire2': (*wire, (2, 0)),
                  'ground_left': (*templates['ground_left'], (3, 0)),
                  'ground': (*templates['ground_right'], (4, 0))}
    links = [(a, 'east', b, 'row') for a, b in (('fork', 'wire1'), ('wire1', 'wire2'), ('wire2', 'ground_left'))]
    links.extend(('ground_left', field, 'ground', field) for field in ('row', 'candidate', 'bad'))
    links.append(('fork', 'below', 'front1', 'below'))
    for z in range(1, 5):
        front, back, valid = f'front{z}', f'back{z}', f'valid{z}'
        components[front] = (*templates['front_top' if z == 4 else 'front'], (0, z))
        components[back] = (*templates['back'], (2, z))
        components[valid] = (*templates['top' if z == 4 else 'regular'], (4, z))
        links.extend((front, field, back, field) for field in _MIDDLE)
        links.extend((back, field, valid, field) for field in _CHECKS)
        links.append(('ground' if z == 1 else f'valid{z-1}', 'accepted', valid, 'previous'))
        if z < 4:
            links.append((front, 'target', f'front{z+1}', 'below'))
    bp, report = join_components(components, links)
    original = report['inputs']
    report['inputs'] = {'target0': original['fork_row'], 'candidate0': original['ground_left_candidate']}
    report['inputs'].update({f'{name}{z}': original[f'front{z}_{key}'] for z in range(1, 5)
                             for name, key in (('target', 'row'), ('candidate', 'candidate'))})
    report['outputs'] = {'accepted': report['outputs']['valid4_accepted']}
    report.update(input_rows='bottom_to_top', corridor_boards=[0, 1, 2],
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线 S 前态追加许可')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
