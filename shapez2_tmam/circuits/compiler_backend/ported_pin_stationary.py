"""保留顶针活图的原色，核对五行 G 可达标记。"""

import argparse
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Literal, Ref
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_closure_logic import _choose, _eq, _gate, _model, _rotate, _split
from .ported_join import join_components
from .ported_kg_support import _CRYSTAL, _marks, _occupied, _place
from .ported_layout import Notch
from .ported_replay import BatchReplay
from .ported_support_scan import _decode

_RULES = Rules()
_FULL_ROUND = Literal(_RULES.parse('CuCuCuCu'))
_FILLS = tuple(Literal(_RULES.parse(code)) for code in ('CuCu----', '----CuCu'))
_DATA = ('target', 'stationary', 'reached')
_LANES = ((4, 0), (8, 1), (11, 2), (13, 0))


def _live():
    def rows(c, p):
        source, deleted = p['source'], p['deleted']
        net = CornerProgram(c)
        front, back = (_occupied(c, c.add('VirtualHalfCutter', _rotate(c, deleted, turns))) for turns in (0, 2))
        remainder, top = _split(c, c.add('VirtualStacker', _FULL_ROUND, source))
        clean = _gate(c, 'If', top, remainder)
        filler = _choose(c, front, _FILLS[1], _FILLS[0])
        other = _choose(c, _occupied(c, clean), clean, filler)
        swap = c.add('VirtualHalvesSwapper', source, other)
        # 合法删除掩码由晶体融合分量组成。若还有保留晶体，它和被删晶体只能是相对单格。
        # 对半交换可以保留含幸存晶体的原色半行，并替换另一半内的被删晶体。
        clean_if_both = _gate(c, 'If', clean, net.and_(front, back))
        keep_back = _gate(c, 'If', Ref(swap.node, 1), net.and_(front, net.not_(back)))
        keep_front = _gate(c, 'If', swap, net.and_(back, net.not_(front)))
        unchanged = _gate(c, 'If', source, net.not_(net.or_(front, back)))
        c.aliases.append((unchanged, keep_front, keep_back, clean_if_both))
        return {'live': unchanged, 'compare': unchanged}
    return _model(('source', 'deleted'), rows)


def _matches(c, p):
    net = CornerProgram(c)
    rotated = {name: _rotate(c, p[name], 1) for name in ('live', *_DATA)}
    marks = []
    for view in (p, rotated):
        cell, target, fixed, actual = (c.add('VirtualAnalyzer', view[name]) for name in ('live', *_DATA))
        crystal = _eq(c, cell, _CRYSTAL)
        expected = net.and_(_occupied(c, cell), net.or_(net.and_(crystal, _eq(c, target, _CRYSTAL)),
                                                        net.and_(net.not_(crystal), _occupied(c, fixed))))
        marks.append(_eq(c, expected, _occupied(c, actual)))
    return net.and_(*marks)


def _compare_first():
    def compare(c, p):
        return {'first_ok': _matches(c, p)} | {name: _rotate(c, p[name], 2) for name in _DATA}
    return _model(('live', *_DATA), compare)


def _compare_second(last):
    def compare(c, p):
        turned = p | {'live': _rotate(c, p['live'], 2)}
        ok = CornerProgram(c).and_(_matches(c, turned), p['first_ok'], p['prior_ok'])
        return {'forward': p['live'], 'stationary_ok' if last else 'row_ok': ok}
    return _model(('live', *_DATA, 'first_ok', 'prior_ok'), compare)


def _ground():
    def make(c, p):
        occupied = [_occupied(c, cell) for cell in _decode(c, p['source'])]
        pins, _ = _split(c, c.add('VirtualPinPusher', p['source']))
        fixed = _marks(c, occupied)
        return {'live': pins, 'row_ok': _eq(c, fixed, p['reached']), 'source': p['source']}
    # 保持完整目标五行接口。地面固定集由删前 source0 决定。
    return _model(('source', 'reached', 'target0'), make)


def _route(model, inputs, outputs, *, roots=None, **options):
    if roots is not None:
        model.lane_nets = model.parallel_frontier(tuple(model.outputs[name] for name in roots))
    return _place(model, inputs, outputs, **options)


def _parts():
    result = {}
    for role, source in (('live', (8, 0)), ('live_first', Notch(28, 2, 0, 'N'))):
        first = role == 'live_first'
        result[role] = _route(_live(), {'source': source, 'deleted': (9, 0)},
                              {'live': Notch(2, 10, 0, 'W'), 'compare': (8, 0)}, width=2,
                              lanes=_LANES, stride=1 if first else 3, front=1 if first else 5,
                              aligned=False, order_seed=None if first else 61)
    seam = dict(zip((*_DATA, 'first_ok'), ((9, 0), (10, 0), (11, 0), (8, 1)), strict=True))
    right_in = {name: Notch(37, 8 + i, 0, 'E') for i, name in enumerate(_DATA)}
    left_out = {name: Notch(2, y, z, 'W') for name, (y, z) in seam.items()}
    result['first'] = _route(_compare_first(), {'live': (8, 0)} | right_in, left_out, roots=('first_ok',),
                             width=2, lanes=_LANES, stride=2, front=4, aligned=False, budget=850)
    right_seam = {name: Notch(37, y, z, 'E') for name, (y, z) in seam.items()}
    ins = {'live': (8, 0), 'prior_ok': Notch(8, 2, 1, 'N')} | right_seam
    for last in (False, True):
        out = {'stationary_ok': Notch(8, 17, 1, 'S')} if last else {'row_ok': Notch(8, 17, 1, 'S')}
        result['last' if last else 'second'] = _route(_compare_second(last), ins, {'forward': (8, 0)} | out,
                                                     roots=tuple(out), width=2, lanes=((4, 2), (7, 0), (10, 1), (13, 2)),
                                                     stride=1, front=1, aligned=False, budget=950)
    ground_in = {'source': (8, 0), 'reached': Notch(8, 2, 0, 'N'), 'target0': Notch(9, 2, 0, 'N')}
    ground_out = {'live': Notch(2, 9, 0, 'W'), 'source': Notch(8, 17, 0, 'S'),
                  'row_ok': Notch(28, 17, 1, 'S')}
    result['ground'] = _route(_ground(), ground_in, ground_out, width=2, lanes=_LANES, budget=1200,
                             stride=2, front=4, aligned=False)
    return result


def build():
    templates = _parts()
    parts = {'ground': (*templates['ground'], (1, 0))}
    links = [('ground', 'source', 'live1', 'source')]
    previous = 'ground'
    for z in range(1, 5):
        live, first, second = (f'{role}{z}' for role in ('live', 'first', 'second'))
        parts.update({live: (*templates['live_first' if z == 1 else 'live'], (0, z)),
                      second: (*templates['last' if z == 4 else 'second'], (2, z)),
                      first: (*templates['first'], (4, z))})
        links.extend(((live, 'compare', second, 'live'), (second, 'forward', first, 'live'),
                      (previous, 'row_ok', second, 'prior_ok')))
        links.extend((first, name, second, name) for name in (*_DATA, 'first_ok'))
        previous = second
    bp, report = join_components(parts, links)
    inputs, outputs = report['inputs'], report['outputs']
    report['inputs'] = {'source0': inputs['ground_source'], 'reached0': inputs['ground_reached'],
                        'target0': inputs['ground_target0']}
    for z in range(1, 5):
        for name in _DATA:
            index = z - 1 if name == 'stationary' else z
            report['inputs'][f'{name}{index}'] = inputs[f'first{z}_{name}']
        report['inputs'][f'deleted{z-1}'] = inputs[f'live{z}_deleted']
        if z > 1:
            report['inputs'][f'source{z-1}'] = inputs[f'live{z}_source']
    report['outputs'] = {'live0': outputs['ground_live'], 'stationary_ok': outputs['second4_stationary_ok']}
    report['outputs'].update({f'live{z}': outputs[f'live{z}_live'] for z in range(1, 5)})
    report.update(rows='bottom_to_top', target0_used=False, support_inputs={'grounded': 1, 'optional_top': 0},
                  deleted_contract='crystal deletion mask from pin-cap-crystals-wired',
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线顶针静止格筛选')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
