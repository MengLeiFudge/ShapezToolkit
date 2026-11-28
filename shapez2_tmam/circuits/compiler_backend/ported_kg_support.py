"""列 A 四象限五层网格的前馈 K/G 支撑可达。"""

import argparse
from collections import defaultdict
from pathlib import Path
from random import Random

from ...synthesis.physics import Rules
from ..circuit import Literal
from . import _write_blueprint
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _eq, _gate, _model, _rotate
from .ported_floor_wires import orient, wire_floor
from .ported_join import join_components
from .ported_layout import Notch, _layout
from .ported_replay import BatchReplay
from .ported_support_scan import _decode

_RULES = Rules()
_EMPTY = Literal(None)
_CRYSTAL = Literal(_RULES.parse('cu------'))
_PIN = Literal(_RULES.parse('P-------'))
_HALF_MARKS = tuple(tuple(Literal(_RULES.rotate(_RULES.parse(code), q))
                          for code in ('Cu------', '--Cu----', 'CuCu----')) for q in (0, 2))
_SEEDS = tuple(f'{kind}{q}' for q in range(4) for kind in ('s', 'n'))
_REACHED = tuple(f'r{q}' for q in range(4))


def _any(c, values):
    a, b, d, e = values
    return _gate(c, 'Or', _gate(c, 'Or', a, b), _gate(c, 'Or', d, e))


def _occupied(c, part):
    return c.add('LogicGateCompare', part, _EMPTY, config='Bg==')


def _marks(c, reach):
    def merge(values):
        c.aliases.append(tuple(values))
        return values[0]

    def half(index, a, b):
        na, nb = _gate(c, 'Not', a), _gate(c, 'Not', b)
        select = (_gate(c, 'And', a, nb), _gate(c, 'And', na, b), _gate(c, 'And', a, b))
        return merge([_gate(c, 'If', code, active) for code, active in zip(_HALF_MARKS[index], select, strict=True)])

    a, b, d, e = reach
    left, right = half(0, a, b), half(1, d, e)
    # 虚拟堆叠器要求上下料均非空，单边有料时用旁路。
    stack = _gate(c, 'If', c.add('VirtualStacker', left, right), _gate(c, 'And', _occupied(c, left), _occupied(c, right)))
    return merge([stack, _gate(c, 'If', left, _eq(c, right, _EMPTY)), _gate(c, 'If', right, _eq(c, left, _EMPTY))])


def _ground():
    return _model(('row',), lambda c, p: {'reached': _marks(c, [_occupied(c, part) for part in _decode(c, p['row'])])})


def _row_seed(down, back):
    signals = ('row', 'above', 'neighbor', 'old') if down else ('row', 'neighbor')
    flags = () if down else ('grounded',)

    def make(c, p):
        right = {key: _rotate(c, p[key], 1) for key in signals}
        result = {name: p[name] for name in _SEEDS[:4]} if back else {}
        for q, view in enumerate((p, right), 2 * back):
            parts = {key: c.add('VirtualAnalyzer', view[key]) for key in signals}
            row, neighbor = parts['row'], parts['neighbor']
            pin = _eq(c, row, _PIN)
            occupied = _occupied(c, row)
            result[f'n{q}'] = _gate(c, 'And', occupied, _gate(c, 'Not', pin))
            if down:
                pair = _gate(c, 'And', _eq(c, row, _CRYSTAL), _eq(c, parts['above'], _CRYSTAL))
                link = _gate(c, 'And', pair, _occupied(c, neighbor))
                result[f's{q}'] = _gate(c, 'Or', _occupied(c, parts['old']), link)
            else:
                seed = _gate(c, 'And', pin, _gate(c, 'Not', p['grounded']))
                result[f's{q}'] = _gate(c, 'Or', seed, _gate(c, 'And', occupied, _occupied(c, neighbor)))
        if not back:
            result.update({key: _rotate(c, value, 1) for key, value in right.items()})
            result.update({key: p[key] for key in flags})
        return result

    m = _model((*signals, *flags, *(_SEEDS[:4] if back else ())), make)
    q = 2 * back
    m.lane_nets = tuple(m.outputs[f'{field}{i}'] for i in (q, q + 1) for field in ('n', 's'))
    return m


def _spread(c, occupied, seed):
    # 任一奇列和任一偶列相邻；两侧均有格时，所有占用格属于同一分量。
    even = _gate(c, 'Or', occupied[0], occupied[2])
    odd = _gate(c, 'Or', occupied[1], occupied[3])
    hit = _any(c, [_gate(c, 'And', n, s) for n, s in zip(occupied, seed, strict=True)])
    spread = _gate(c, 'And', hit, _gate(c, 'And', even, odd))
    return [_gate(c, 'Or', s, _gate(c, 'And', n, spread)) for n, s in zip(occupied, seed, strict=True)]


def _row_spread():
    def make(c, p):
        nonpin, seed = ([p[f'{kind}{q}'] for q in range(4)] for kind in ('n', 's'))
        return dict(zip(_REACHED, _spread(c, nonpin, seed), strict=True))
    return _model(_SEEDS, make)


def _pack():
    return _model(_REACHED, lambda c, p: {'reached': _marks(c, tuple(p.values()))})


def _validate_row(top, back):
    signals = ('row', 'below', 'mark')
    flags = ('optional_top',) if top else ()

    def make(c, p):
        rotated = {name: _rotate(c, p[name], 1) for name in signals}
        failed = []
        for view in (p, rotated):
            row, below, mark = (c.add('VirtualAnalyzer', view[name]) for name in signals)
            pin = _eq(c, row, _PIN)
            if top:
                required = _gate(c, 'Or', pin, _gate(c, 'Or', _eq(c, row, _CRYSTAL), _gate(c, 'Not', p['optional_top'])))
                present = _gate(c, 'And', _occupied(c, row), required)
                missing = _gate(c, 'And', present, _eq(c, mark, _EMPTY))
            else:
                missing = _gate(c, 'And', _occupied(c, row), _eq(c, mark, _EMPTY))
            suspended = _gate(c, 'And', pin, _eq(c, below, _EMPTY))
            failed.append(_gate(c, 'Or', missing, suspended))
        bad = _gate(c, 'Or', *failed)
        if back:
            accepted = _gate(c, 'Not', _gate(c, 'Or', p['bad'], bad))
            if top:
                accepted = _gate(c, 'And', _gate(c, 'And', p['ok1'], p['ok2']), _gate(c, 'And', p['ok3'], accepted))
            return {'accepted': accepted}
        return {name: _rotate(c, value, 1) for name, value in rotated.items()} | {'bad': bad} | {n: p[n] for n in flags}

    fields = (*signals, *flags, *(('bad',) if back else ()), *(('ok1', 'ok2', 'ok3') if top and back else ()))
    m = _model(fields, make)
    if not back:
        m.lane_nets = m.parallel_frontier((m.outputs['bad'],))
    return m


# 最终四行取第二次上部双行闭包；第一次结果只负责补中行。
_STEPS: tuple[tuple[str, str, int, tuple[str, ...]], ...] = (
    ('ground', 'ground', 0, ()),
    ('second', 'up', 1, ('ground',)),
    ('middle_initial', 'up', 2, ('second',)),
    ('lower_initial', 'up', 3, ('middle_initial',)),
    ('upper_initial', 'up', 4, ('lower_initial',)),
    ('lower_first', 'down', 3, ('lower_initial', 'upper_initial')),
    ('middle', 'down', 2, ('middle_initial', 'lower_first')),
    ('lower_up', 'up', 3, ('middle',)),
    ('upper_up', 'up', 4, ('lower_up',)),
    ('lower', 'down', 3, ('lower_up', 'upper_up')),
    ('upper', 'up', 4, ('lower',)),
)
_FINAL = ('ground', 'second', 'middle', 'lower', 'upper')


_LANES = ((3, 0), (6, 1), (9, 0), (11, 1))
_SEED_SEAM = dict(zip(_SEEDS, ((10, 2), (9, 0), (8, 0), (10, 1), (8, 1), (11, 2), (11, 1), (11, 0)),
                      strict=True))
_MARK_SEAM = dict(zip(_REACHED, ((11, 1), (11, 2), (11, 0), (10, 2)), strict=True))
_SINGLE = {'reached': (8, 0)}


def _board(bp, layout):
    return bp, {side: {name: (0, port) for name, port in layout[side].items()} for side in ('inputs', 'outputs')}


def _place(model, inputs, outputs, *, lanes=_LANES, stride=2, front=2, aligned=True, width=1, budget=950,
           order_seed=None):
    def pad(site, side):
        if isinstance(site, Notch):
            return site
        y, z = site
        return Notch(2 if side == 'W' else 17 + 20 * (width - 1), y, z, side)

    ins = {name: pad(site, 'W') for name, site in inputs.items()}
    outs = {name: pad(site, 'E') for name, site in outputs.items()}
    units = model.units()
    order = {}
    if order_seed is not None:
        rng = Random(order_seed)
        order = {u.nodes[0]: rng.random() for u in units}

    def priority(unit):
        return unit.column, order[unit.nodes[0]]

    return _board(*_layout(model, units, f'Foundation_1x{width}', 0, stride, lanes, ins, outs,
                           front=front, align_columns=aligned, route_budget=budget, placement_order=priority if order else None))


def _chain(parts, positions):
    components = {str(i): (*part, point) for i, (part, point) in enumerate(zip(parts, positions, strict=True))}
    links = [(str(i), form, str(i + 1), form) for i, (_, r) in enumerate(parts[:-1]) for form in r['outputs']]
    bp, ports = join_components(components, links)
    return bp, {side: {name.split('_', 1)[1]: port for name, port in ports[side].items()}
                for side in ('inputs', 'outputs')}


def _propagation_templates():
    first_half = {name: _SEED_SEAM[name] for name in _SEEDS[:4]}
    up_data = {'row': (10, 0), 'neighbor': (11, 0), 'grounded': (8, 1)}
    down_data = {'row': (10, 0), 'above': (11, 0), 'neighbor': (8, 1), 'old': (9, 1)}
    up_front = _place(_row_seed(False, False), {'row': (8, 0), 'neighbor': (9, 0), 'grounded': (10, 0)},
                      up_data | first_half, budget=650)
    down_front = _place(_row_seed(True, False), {'row': (9, 0), 'above': (9, 2), 'neighbor': (9, 1), 'old': (8, 2)},
                        down_data | first_half, lanes=((4, 0), (8, 1), (11, 2), (13, 0)),
                        stride=1, front=3, aligned=False)
    north = {name: Notch(x, 2, z, 'N') for name, (x, z) in _SEED_SEAM.items()}
    south = {name: Notch(x, 17, z, 'S') for name, (x, z) in _SEED_SEAM.items()}
    west = {name: Notch(2, 19 - y, z, 'W') for name, (y, z) in _MARK_SEAM.items()}
    up_back = _place(_row_seed(False, True), up_data | first_half, south, stride=1, front=4, budget=650)
    down_back = _place(_row_seed(True, True), down_data | first_half, south,
                       lanes=((3, 0), (4, 0), (7, 2), (10, 0)), stride=2, front=1, budget=400)
    spread = _place(_row_spread(), north, west, lanes=((3, 2), (10, 0), (12, 0), (13, 0)),
                    stride=2, front=4, budget=900)
    pack = orient(_place(_pack(), _MARK_SEAM, _SINGLE, lanes=((4, 0), (8, 1), (11, 2), (13, 0)),
                         stride=1, front=4, budget=650), 2)
    ground = _place(_ground(), {'row': (8, 0)}, _SINGLE, lanes=((6, 1), (7, 0), (8, 1), (12, 0)),
                    stride=1, front=1, budget=400)
    # 四板围成 2×2，输入和结果在同一侧汇到共享主干。
    fold = ((0, 0), (1, 0), (1, 1), (0, 1))
    return {'ground': ground, 'up': _chain((up_front, up_back, spread, pack), fold),
            'down': _chain((down_front, down_back, spread, pack), fold)}


def _result_templates():
    check_in = {'row': (8, 0), 'below': (9, 0), 'mark': (10, 0)}
    check_out = {'row': (9, 0), 'below': (10, 0), 'mark': (11, 0), 'bad': (8, 1)}
    front = _place(_validate_row(False, False), check_in, check_out, aligned=False, budget=650)
    back = _place(_validate_row(False, True), check_out, {'accepted': (8, 0)},
                  lanes=((3, 0),), front=3, budget=650)
    top = _place(_validate_row(True, False), {'row': (9, 1), 'below': (9, 0), 'mark': (8, 1), 'optional_top': (10, 1)},
                 {'row': (8, 0), 'below': (9, 0), 'mark': (10, 0), 'bad': (11, 0), 'optional_top': (8, 1)},
                 lanes=((5, 0), (11, 1), (10, 0), (11, 2)), stride=3, front=4, width=2, budget=800)
    last_inputs = {'row': (8, 0), 'below': (9, 0), 'mark': (10, 0), 'bad': (11, 0), 'optional_top': (8, 1),
                   'ok1': (9, 1), 'ok2': (10, 1), 'ok3': (11, 1)}
    top_last = _place(_validate_row(True, True), last_inputs, {'accepted': (8, 0)},
                      lanes=((5, 0), (11, 1), (10, 0), (11, 2)), stride=1, front=4, width=2, budget=1000)
    return {'ordinary': _chain((front, back), ((0, 0), (1, 0))), 'top': top, 'top_last': top_last}


def _public_bus(names):
    ins = {n: Notch(8 + i % 4, 2, i // 4, 'N') for i, n in enumerate(names)}
    outs = {n: Notch(p.x, 17, p.level, 'S') for n, p in ins.items()}
    return _board(*_wire_corridor('Foundation_1x1', {n: n for n in names}, ins, outs))


def _components():
    propagation = _propagation_templates()
    checks = _result_templates()
    rows = tuple(f'row{z}' for z in range(5))
    marks = tuple(f'reached_row{z}' for z in range(5))
    parts = {name: propagation[direction] for name, direction, _, _ in _STEPS}
    parts.update(**{f'c{z}': checks['ordinary'] for z in range(1, 4)},
                 c4=checks['top'], c4b=checks['top_last'], input=_public_bus((*rows, 'grounded', 'optional_top')),
                 output=_public_bus(marks))
    nets = defaultdict(list)
    for name, direction, z, previous in _STEPS:
        nets['input', rows[z]].append((name, 'row'))
        if direction == 'up':
            nets['input', 'grounded'].append((name, 'grounded'))
            neighbor, = previous
            nets[neighbor, 'reached'].append((name, 'neighbor'))
        elif direction == 'down':
            old, neighbor = previous
            nets['input', rows[z + 1]].append((name, 'above'))
            nets[old, 'reached'].append((name, 'old'))
            nets[neighbor, 'reached'].append((name, 'neighbor'))
    for z, name in enumerate(_FINAL):
        nets[name, 'reached'].append(('output', marks[z]))
        if z:
            module = f'c{z}'
            nets[name, 'reached'].append((module, 'mark'))
            nets['input', rows[z]].append((module, 'row'))
            nets['input', rows[z - 1]].append((module, 'below'))
            if z < 4:
                nets[module, 'accepted'].append(('c4b', f'ok{z}'))
    nets['input', 'optional_top'].append(('c4', 'optional_top'))
    for field in ('row', 'below', 'mark', 'optional_top', 'bad'):
        nets['c4', field].append(('c4b', field))
    return parts, nets


# 各条带的岛格原点与旋转。跨板端口和走廊仍由总装器生成。
_PLAN = {
    'input': (-2, 8, 2), 'output': (6, -2, 3), 'ground': (-1, 5, 1),
    'c1': (-2, -1, 3), 'c2': (0, -2, 0), 'c3': (3, -1, 0), 'c4': (-2, 2, 3), 'c4b': (-3, -1, 3),
    'second': (0, 0, 0), 'middle_initial': (5, 0, 1), 'lower_initial': (0, 4, 2),
    'upper_initial': (1, 8, 2), 'lower_first': (1, 6, 2), 'middle': (3, 1, 0),
    'lower_up': (4, 6, 0), 'upper_up': (0, 2, 2), 'lower': (3, 3, 0), 'upper': (4, 8, 0),
}


def build():
    """生成前馈 K/G 网表，输入沿用旧支撑扫描器的列 A 前提。"""
    parts, nets = _components()
    components = {n: (*orient(parts[n], turn), (x, y)) for n, (x, y, turn) in _PLAN.items()}
    # 复用拥塞较低的布线顺序，种子固定以便重导。
    sequence = list(nets.items())
    Random(20994191).shuffle(sequence)
    bp, report = wire_floor(components, dict(sequence), (-4, -3, 8, 11), reuse_weight=48, capacity=19)
    report['inputs'] = {name.removeprefix('input_'): port for name, port in report['inputs'].items()}
    report['outputs'] = {name.removeprefix('output_').removeprefix('c4b_'): port
                         for name, port in report['outputs'].items()}
    report['corridor_boards'] = [0, 1, *report['corridor_boards']]
    report.update(input_rows='bottom_to_top', columns_admissible_required=True,
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线 K/G 支撑扫描')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
