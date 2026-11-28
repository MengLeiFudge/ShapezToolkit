"""四象限五层顶针族递归准入的本地组合判据。"""

import argparse
from functools import partial
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_closure_logic import _choose, _eq, _gate, _lt, _model, _rotate
from .ported_join import join_components
from .ported_kg_support import _CRYSTAL, _EMPTY, _PIN, _any, _place
from .ported_layout import Notch
from .ported_pin_crystals import _DOWN, _MASK_SEAM, _cap_bits, _mask_low
from .ported_replay import BatchReplay
from .ported_support_scan import _decode

_RULES = Rules()
_LOW = tuple(f'row{z}' for z in range(4))
_FIVE = (*_LOW, 'row4')
_SOURCE_BANDS = ('admissible', 'seen1', 'seen2', 'seen3')
_LOW_MATERIAL = ('c0', 'c1', 'e0', 'e1', 'p0', 'p1')
_HIGH_MATERIAL = ('c2', 'c3', 'c4', 'e2', 'e3', 'p2', 'p3')
_LOW_HANDOFF = ('c1', 'e0', 'e1', 'p0', 'p1', 'nearest1')
_UPPER_HANDOFF = ('c1', 'c2', 'c3', 'c4', 'e2', 'e3', 'p2', 'nearest1')


def _template():
    def make(c, p):
        # 先用针占住掩码位，合成整行后结晶，避免堆叠时打碎单格晶体。
        codes = [(Literal(_RULES.rotate(_RULES.parse('P-------'), q)),
                  Literal(_RULES.rotate(_RULES.parse('Cu------'), q))) for q in range(4)]
        a, b, d, e = (_choose(c, bit, pin, plain)
                      for bit, (pin, plain) in zip((p[name] for name in _DOWN), codes, strict=True))
        base = c.add('VirtualStacker', c.add('VirtualStacker', a, b), c.add('VirtualStacker', d, e))
        template = c.add('VirtualCrystalGenerator', base, Literal('color:r'))
        return {'row4': template, 'template4': template}
    return _model(_DOWN, make)


def _source_reader(last):
    def make(c, p):
        parts = [c.add('VirtualAnalyzer', p[name]) for name in _FIVE]
        material = {f'{kind}{z}': _eq(c, parts[z], code) for kind, code, n in
                    (('c', _CRYSTAL, 5), ('e', _EMPTY, 4), ('p', _PIN, 4)) for z in range(n)}
        forwarded = {} if last else {name: _rotate(c, p[name], 1) for name in _FIVE}
        return forwarded | material
    return _model(_FIVE, make)


def _low_check():
    def make(c, p):
        net = CornerProgram(c)
        both, either, neg = net.and_, net.or_, net.not_
        e0, e1, p0, p1, c0, c1 = (p[name] for name in ('e0', 'e1', 'p0', 'p1', 'c0', 'c1'))
        ordinary0, ordinary1 = (neg(either(p[f'e{z}'], p[f'p{z}'], p[f'c{z}'])) for z in range(2))
        valid = neg(either(c0, both(e0, p1), both(neg(p0), c1)))
        result = {name: p[name] for name in _LOW_HANDOFF if name != 'nearest1'}
        result['nearest1'] = either(ordinary1, both(e1, ordinary0))
        return result | {'column_ok': valid} | {name: p[name] for name in _HIGH_MATERIAL}
    return _model((*_LOW_MATERIAL, *_HIGH_MATERIAL), make)


def _high_check():
    def make(c, p):
        net = CornerProgram(c)
        both, either, neg = net.and_, net.or_, net.not_
        e0, e1, e2, e3 = (p[f'e{z}'] for z in range(4))
        p0, p1, p2, p3 = (p[f'p{z}'] for z in range(4))
        c2, c3, c4 = (p[f'c{z}'] for z in range(2, 5))
        above2 = either(c3, c4)
        two_gaps = either(both(e0, e1), both(e2, e3), both(either(e0, e1), either(e2, e3)))
        base_bad = either(both(c2, either(e1, neg(p0))), both(above2, neg(p0), neg(two_gaps)))
        # 底晶和无底针的第1层晶体已在低层板排除。
        floating = either(both(e1, p2), both(e2, p3))
        p01 = both(p0, p1)
        outside = either(both(above2, either(both(p1, neg(p0)), both(p2, neg(p01)))),
                         both(p3, neg(both(p01, p2)), c4))
        valid = both(p['column_ok'], neg(either(base_bad, floating, outside)))
        return {name: p[name] for name in _UPPER_HANDOFF} | {'column_ok': valid}
    return _model((*_HIGH_MATERIAL, *_LOW_HANDOFF, 'column_ok'), make)


def _upper_check(first):
    def make(c, p):
        net = CornerProgram(c)
        both, either, neg = net.and_, net.or_, net.not_
        c1, c2, c3, c4, e2, e3, p2, nearest1 = (p[name] for name in _UPPER_HANDOFF)
        nearest2 = either(neg(either(e2, p2, c2)), both(e2, nearest1))
        unsupported = either(both(c3, e2, neg(nearest1)), both(c4, e3, neg(nearest2)))
        gap = either(both(e2, c1, either(c3, c4)), both(e3, either(c1, c2), c4))
        valid = both(p['column_ok'], neg(either(unsupported, gap)))
        seen = dict(zip(_SOURCE_BANDS[1:], (c1, c2, c3), strict=True))
        if not first:
            valid = both(p['admissible'], valid)
            seen = {name: either(p[name], signal) for name, signal in seen.items()}
        return {'admissible': valid} | seen
    return _model((*_UPPER_HANDOFF, 'column_ok', *(() if first else _SOURCE_BANDS)), make)


def _pushed_rank(level):
    def make(c, p):
        seen = _any(c, [_eq(c, part, _CRYSTAL) for part in _decode(c, p['row'])])
        return {'rank': _choose(c, seen, Literal(level), p.get('rank', Literal(5)))}
    return _model(('row',) if level == 4 else ('row', 'rank'), make)


def _verdict():
    def make(c, p):
        rank = p['rank']
        # 通过容量检查的前态底层无晶体，最低晶层只需比较第1至3层。
        net = CornerProgram(c)
        lower = net.or_(*(_gate(c, 'And', p[f'seen{z}'], _lt(c, Literal(z), rank)) for z in range(1, 4)))
        valid = _gate(c, 'And', p['admissible'], _lt(c, rank, Literal(5)))
        return {'local_ok': _gate(c, 'And', valid, lower)}
    return _model((*_SOURCE_BANDS, 'rank'), make)


_LANES = ((4, 0), (8, 1), (11, 2), (13, 0))
_LOW_LANES = ((3, 0), (6, 1), (9, 0), (11, 1))
_SUMMARY = dict(zip(_SOURCE_BANDS, ((9, 1), (10, 1), (11, 1), (8, 2)), strict=True))
_ROWS = dict(zip(_FIVE, ((8, 0), (9, 0), (10, 0), (11, 0), (8, 1)), strict=True))
_RANK = (10, 0)


def _edge(positions, side):
    y = 2 if side == 'N' else 17
    return {name: Notch(x, y, z, side) for name, (x, z) in positions.items()}


def _tile_ports(names, tile=0):
    return {name: (8 + 20 * tile + i % 4, i // 4) for i, name in enumerate(names)}


def _routed(model, inputs, outputs, roots, *, frontier=False, lanes=_LANES, stride=1, front=1,
            aligned=False, width=1, budget=500, order_seed=None):
    lanes_in_use = tuple(model.outputs[name] for name in roots)
    model.lane_nets = model.parallel_frontier(lanes_in_use) if frontier else lanes_in_use
    return _place(model, inputs, outputs, width=width, lanes=lanes, stride=stride, front=front, aligned=aligned,
                  budget=budget, order_seed=order_seed)


def _source_parts():
    material = _tile_ports(_LOW_MATERIAL, 1) | _tile_ports(_HIGH_MATERIAL)
    low = {name: material[name] for name in (*_LOW_HANDOFF[:-1], *_HIGH_MATERIAL)}
    low.update(nearest1=(30, 1), column_ok=(31, 1))
    upper_names = (*_UPPER_HANDOFF, 'column_ok')
    upper = {name: (8 + i % 4 + (20 if i >= 5 else 0), i // 4) for i, name in enumerate(upper_names)}
    last_ports = _tile_ports(_SOURCE_BANDS, 1)
    high_lanes = ((3, 2), (8, 0), (9, 1), (12, 2))
    readers = {}
    for q in (0, 1, 3):
        ins = _edge(_tile_ports(_LOW), 'N') | {'row4': (8, 1)} if q == 0 else _ROWS
        outs = _edge(material, 'S') | ({} if q == 3 else _ROWS)
        route = (partial(_routed, lanes=_LOW_LANES, stride=3, front=2, aligned=True, budget=1400,
                         order_seed=41465, frontier=True) if q == 1 else _routed)
        readers[q] = route(_source_reader(q == 3), ins, outs, ('c0', 'c1', 'c2', 'c3'), width=2)
    low_board = _routed(_low_check(), _edge(material, 'N'), _edge(low, 'S'), ('nearest1', 'column_ok'),
                        width=2, lanes=_LOW_LANES, budget=900, frontier=True)
    high_board = _routed(_high_check(), _edge(low, 'N'), _edge(upper, 'S'), ('nearest1', 'column_ok'),
                         width=2, lanes=high_lanes, stride=4, front=2, order_seed=20485)
    summary_boards = {}
    routes = {0: partial(_routed, lanes=high_lanes, stride=4, front=2, budget=900, order_seed=25219),
              1: partial(_routed, lanes=_LOW_LANES, front=4, order_seed=58424, frontier=True),
              3: partial(_routed, lanes=((4, 0), (7, 1), (10, 2), (13, 0)), stride=3, front=4,
                         aligned=True, order_seed=3945, frontier=True)}
    for q, route in routes.items():
        ins = _edge(upper, 'N') | ({} if q == 0 else _SUMMARY)
        outs = _edge(last_ports, 'S') if q == 3 else _SUMMARY
        summary_boards[q] = route(_upper_check(q == 0), ins, outs, _SOURCE_BANDS, width=2)
    return readers, low_board, high_board, summary_boards, tuple(material), tuple(low), upper_names


def build():
    """生成五层递归模板准入，低四行直接从来源接至 G 扫描。"""
    readers, low, high, summaries, material_ports, low_ports, high_ports = _source_parts()
    bit_pads = _tile_ports(_DOWN)
    small = partial(_routed, stride=3, budget=950, order_seed=94076, frontier=True)
    mask = small(_cap_bits(True), _MASK_SEAM, _edge(bit_pads, 'N'), ('d2',))
    template = small(_template(), _edge(bit_pads, 'S'), {'row4': (8, 1)} | _edge({'template4': (8, 0)}, 'N'),
                     ('row4',))
    verdict = _routed(_verdict(), _edge(_tile_ports(_SOURCE_BANDS), 'N') | {'rank': _RANK},
                      {'local_ok': (10, 0)}, ('local_ok',))
    parts = {'mask_in': (*_mask_low(), (0, 1)), 'mask': (*mask, (2, 1)), 'template': (*template, (2, 0)),
             'verdict': (*verdict, (10, 4))}
    links = [('mask_in', name, 'mask', name) for name in _MASK_SEAM]
    links.extend(('mask', name, 'template', name) for name in _DOWN)
    links.append(('template', 'row4', 'read0', 'row4'))
    for q in range(4):
        variant = 1 if q == 2 else q
        x = 3 + 2 * q
        reader, low_name, high_name, summary = (f'{name}{q}' for name in ('read', 'low', 'high', 'summary'))
        parts.update({reader: (*readers[variant], (x, 0)), low_name: (*low, (x, 1)),
                      high_name: (*high, (x, 2)), summary: (*summaries[variant], (x, 3))})
        for start, end, names in ((reader, low_name, material_ports), (low_name, high_name, low_ports),
                                  (high_name, summary, high_ports)):
            links.extend((start, name, end, name) for name in names)
        if q < 3:
            links.extend((reader, name, f'read{q + 1}', name) for name in _FIVE)
        links.extend((summary, name, f'summary{q + 1}' if q < 3 else 'verdict', name) for name in _SOURCE_BANDS)
    for z in range(4, -1, -1):
        name = f'pushed{z}'
        ins = _edge({'row': (8, 0)}, 'S') | ({} if z == 4 else {'rank': _RANK})
        rank = small(_pushed_rank(z), ins, {'rank': _RANK}, ('rank',))
        parts[name] = (*rank, (9 - z, 4))
        links.append((name, 'rank', f'pushed{z - 1}' if z else 'verdict', 'rank'))
    blueprint, report = join_components(parts, links)
    inputs, outputs = report['inputs'], report['outputs']
    report['inputs'] = {'mask': inputs['mask_in_mask']} | {f'source{z}': inputs[f'read0_row{z}'] for z in range(4)} | {
        f'pushed{z}': inputs[f'pushed{z}_row'] for z in range(5)
    }
    report['outputs'] = {'local_ok': outputs['verdict_local_ok'], 'template4': outputs['template_template4']}
    report.update(input_rows='bottom_to_top', mask_bits='bit q selects crystal in quadrant q, integer 0..15',
                  template_rows={**{f'row{z}': f'source{z}' for z in range(4)}, 'row4': 'template4'},
                  support_inputs={'grounded': 1, 'optional_top': 1},
                  dependency_nodes=BatchReplay(blueprint, report).combinational_depth())
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线顶针族递归准入')
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
