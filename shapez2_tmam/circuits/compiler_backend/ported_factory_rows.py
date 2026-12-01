"""从整厂原色行生成闭包材料字和尾针逆推上界。"""

import argparse
from functools import partial
from pathlib import Path

from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from . import ported_leaf_packets as packet
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _pack, _wire
from ._parallel import compute_scope, ordered_map
from .ported_closure_logic import _CRYSTAL, _EMPTY, _PIN, _eq, _gate, _lt, _rotate, _split
from .ported_closure_regions import target_column
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import orient
from .ported_leaf_recipe import _build_part
from .ported_pin_enum import _ONE, _ZERO
from .ported_replay import BatchReplay

_ROW = tuple(f'row{z}' for z in range(5))
_QUADRANTS = range(4)


def _fanout(c, p):
    row = p['row']
    return {'q0': _gate(c, 'If', row, _ONE), **{f'q{q}': _rotate(c, row, q) for q in range(1, 4)}}


def _upper(c, p):
    lower, z4 = _split(c, p['word'])
    low, z3 = _split(c, lower)
    n = CornerProgram(c)
    return {'low': low, 'high_crystal': n.or_(_eq(c, z4, _CRYSTAL), _eq(c, z3, _CRYSTAL)),
            'empty3': _eq(c, z3, _EMPTY)}


def _bound(c, p):
    lower, z2 = _split(c, p['low'])
    z0, z1 = _split(c, lower)
    n = CornerProgram(c)
    a, b, d = (_eq(c, row, _EMPTY) for row in (z0, z1, z2))
    room = n.or_(n.and_(a, b), n.and_(d, p['empty3']), n.and_(n.or_(a, b), n.or_(d, p['empty3'])))
    bound = packet.call(c, 'pin_prefix', '_pin_prefix_limit', p, base_crystal=_eq(c, z0, _CRYSTAL),
                        base_pin=_eq(c, z0, _PIN), crystal1=_eq(c, z1, _CRYSTAL),
                        crystal2=_eq(c, z2, _CRYSTAL), empty1=b, room=room)
    return {'bound': bound, 'possible': _lt(c, Literal(-1), bound)}


def _summary(c, p):
    n = CornerProgram(c)
    admissible = n.and_(*(p[f'admissible{q}'] for q in _QUADRANTS))
    has_crystal = n.or_(*(_lt(c, _ZERO, p[f'h{q}']) for q in _QUADRANTS))
    return {'columns_ok': admissible, 'has_crystal': has_crystal,
            'eligible': n.and_(admissible, has_crystal, *(p[f'possible{q}'] for q in _QUADRANTS))}


def _model_tasks():
    yield 'rows', packet.part(('row',), _fanout)
    yield 'upper', packet.part(('word',), _upper)
    yield 'bound', packet.part(('low', 'high_crystal', 'empty3'), _bound)
    yield 'summary', packet.part(tuple(f'{name}{q}' for name in ('admissible', 'h', 'possible') for q in _QUADRANTS),
                                 _summary)


def _add(parts, template, name, mapping):
    for subpart, (bp, report) in template.items():
        parts[name if len(template) == 1 else f'{name}_{subpart}'] = bp, {
            side: {mapping.get(key, f'{name}_{key}'): port for key, port in report[side].items()}
            for side in ('inputs', 'outputs')
        }


def _parts():
    templates = dict(zip(('rows', 'upper', 'bound', 'summary'),
                         ordered_map(_build_part, _model_tasks()), strict=True))
    templates = {name: {key: orient(value[0]) for key, value in group.items()} for name, group in templates.items()}
    parts = {}
    column = {'column': orient(target_column(from_rows=True))}
    for z, row in enumerate(_ROW):
        _add(parts, templates['rows'], f'rotate{z}', {'row': row,
             **{f'q{q}': f'row{z}_q{q}' for q in _QUADRANTS}})
    for q in _QUADRANTS:
        _add(parts, column, f'column{q}', {**{row: f'{row}_q{q}' for row in _ROW},
             'word': f'word{q}', 'height': f'h{q}', 'admissible': f'admissible{q}'})
        signals = {field: f'{field}{q}' for field in ('word', 'low', 'high_crystal', 'empty3', 'bound', 'possible')}
        _add(parts, templates['upper'], f'upper{q}', signals)
        _add(parts, templates['bound'], f'bound{q}', signals)
    signals = ('columns_ok', 'has_crystal', 'eligible',
               *(f'{field}{q}' for field in ('admissible', 'h', 'possible') for q in _QUADRANTS))
    _add(parts, templates['summary'], 'summary', {field: field for field in signals})
    return parts


@compute_scope()
def build():
    """保留固定五层中的空层，按整厂四列顺序发布标记字与前缀上界。"""
    parts = _parts()
    origins, nets = _graph(parts, _ROW)
    fields = ('columns_ok', 'has_crystal', 'eligible',
              *(f'{field}{q}' for field in ('word', 'h', 'bound') for q in _QUADRANTS))
    published = {origins[field]: field for field in fields if origins[field] in nets}
    placed, bounds = _pack(parts, {source: sinks for source, sinks in nets.items() if source[0] is not None}, 53)
    bp, report = trim_unused_wires(*_wire(placed, {source: sinks for source, sinks in nets.items()
                                                  if source[0] is not None or len(sinks) > 1},
                                          published, bounds, partial(LeafFloor, use_jumps=False),
                                          blank_cost=2, route_attempts=56, retries=12))
    if set(report['inputs']) != set(_ROW) or set(report['outputs']) != set(fields):
        raise ValueError('整厂材料行端口与接口表不一致')
    report.update(component='factory-rows-wired', dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出整厂有线原色行材料与尾针上界')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
