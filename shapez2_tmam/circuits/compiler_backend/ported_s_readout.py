"""有线 S 前态原色行提取。"""

import argparse
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Literal, Ref, _TYPES
from ..corner_program import CornerProgram
from ..foundations import TILE_SIZE
from . import _write_blueprint
from .ported_closure_logic import _choose, _eq, _gate, _model, _rotate, _split
from .ported_join import join_components
from .ported_kg_support import _CRYSTAL, _EMPTY, _PIN, _occupied, _place
from .ported_layout import Notch
from .ported_replay import BatchReplay

_RULES = Rules()
_WORDS = tuple(Literal(_RULES.parse(':'.join(['Cu------'] * n))) for n in range(1, 6))
_COLS = range(4)
_CRYSTAL_SEED = Literal(_RULES.parse('P-CuCuCu'))
_YZ = {'target': (8, 0), 'pair': (9, 0), 'half': (10, 0), 'candidate': (9, 0)}
_LANES = ((4, 0), (8, 1), (11, 2), (13, 0))
_FLAT_LANES = ((4, 0), (7, 0), (10, 0), (13, 0))
_FOLD_LANES = ((4, 2), (5, 1), (10, 2), (11, 0))


def _encode_count():
    def encode(c, p):
        choices = [_gate(c, 'If', word, _eq(c, p['count'], Literal(n))) for n, word in enumerate(_WORDS, 1)]
        c.aliases.append(tuple(choices))
        return {'remaining': choices[0]}

    return _model(('count',), encode)


def _combine_halves(c, front, back):
    """只拼接互不重叠的半形，保持已有晶体颜色和连通块。"""
    neither_front = _eq(c, front, _EMPTY)
    neither_back = _eq(c, back, _EMPTY)
    swapped = c.add('VirtualHalvesSwapper', front, back)
    together = _gate(c, 'If', swapped, _occupied(c, back))
    front_only = _gate(c, 'If', front, neither_back)
    back_only = _gate(c, 'If', back, neither_front)
    c.aliases.append((together, front_only, back_only))
    return together


def _candidate_cell(q, last):
    inputs = ('target', 'remaining') + (('pair',) if q % 2 else ()) + (('half',) if q >= 2 else ())

    def cell(c, p):
        net = CornerProgram(c)
        material = c.add('VirtualAnalyzer', p['target'])
        color = Ref(material.node, 1)
        used = _occupied(c, material)
        crystal = _eq(c, material, _CRYSTAL)
        pin = _eq(c, material, _PIN)
        plain = _gate(c, 'If', c.add('VirtualPainter', material, color), net.not_(crystal))
        # 预填三个普通格，让虚拟结晶只生成一个可安全切取的晶体。
        filled = c.add('VirtualCrystalGenerator', _CRYSTAL_SEED, color)
        right = c.add('VirtualHalfCutter', filled)
        turned = c.add('VirtualRotator', right)
        single = _rotate(c, c.add('VirtualHalfCutter', turned), 1)
        crystal_cell = _gate(c, 'If', single, crystal)
        pin_cell = _gate(c, 'If', _PIN, pin)
        c.aliases.append((plain, crystal_cell, pin_cell))
        remaining = p['remaining']
        selected = _gate(c, 'If', plain, remaining)
        result = {}
        if q in (0, 2):
            result['pair'] = _rotate(c, selected, 1)
        else:
            combined = c.add('VirtualRotator', _combine_halves(c, selected, p['pair']))
            if q == 1:
                result['half'] = combined
            else:
                result['candidate'] = _combine_halves(c, p['half'], _rotate(c, combined, 2))
        if q == 2:
            result['half'] = p['half']
        if q != 3:
            result['target'] = _rotate(c, p['target'], 1)
        if not last:
            rest, _ = _split(c, remaining)
            result['remaining'] = _choose(c, used, rest, remaining)
        return result

    return _model(inputs, cell)


def _cell_board(q, last):
    model = _candidate_cell(q, last)
    west = {'remaining': Notch(8, 2, 0, 'N')} | _YZ
    east = {'remaining': Notch(8, 17, 0, 'S')} | _YZ
    inputs = {name: west[name] for name in model.inputs}
    outputs = {name: east[name] for name in model.outputs}
    lanes = _LANES
    stride, front, aligned = 2, 3, False
    model.lane_nets = tuple(model.outputs.values())
    if q == 0 and not last:
        lanes, stride, aligned = _FLAT_LANES, 1, True
    elif q == 1:
        model.lane_nets = model.parallel_frontier(model.lane_nets)
        stride, front, aligned = 3, 0, True
    elif q == 2 and not last:
        stride, front = 3, 0
    elif q == 3:
        model.lane_nets = ()
        lanes = _FOLD_LANES
        stride, front, aligned = (3, 4, True) if last else (2, 1, True)
    width = 2 if q in (1, 3) else 1
    return _place(model, inputs, outputs, width=width, lanes=lanes, stride=stride, front=front,
                  aligned=aligned, budget=650)


def _count_board():
    model = _encode_count()
    return _place(model, {'count': Notch(8, 2, 0, 'N')}, {'remaining': Notch(8, 17, 0, 'S')},
                  lanes=_LANES, stride=1, front=1, aligned=False)


def _merge_count(encoder, first, wide):
    count_bp, count_ports = encoder
    row_bp, row_ports = first
    count = count_bp['BP']['Entries'][0]
    row = row_bp['BP']['Entries'][0]
    # L3 的旋转锚点在下行，竖排 1×2 的锚点在上行。
    lift = 0 if wide else TILE_SIZE
    _, tx = count_ports['outputs']['remaining']
    _, rx = row_ports['inputs']['remaining']
    if (tx['X'], tx['L'], tx['R']) != (rx['X'], rx['L'], rx['R']):
        raise ValueError('计数编码与首行没有对齐的南北凹口')

    def move(point, dy):
        return dict(point, Y=point['Y'] + dy)

    def entries(platform, skip, dy):
        site = tuple(skip.get(key, 0) for key in ('X', 'Y', 'L'))
        return [move(item, dy) for item in platform['B']['Entries']
                if tuple(item.get(key, 0) for key in ('X', 'Y', 'L')) != site]

    edge = [{**rx, 'Y': y, 'T': _TYPES['WireForward']} for y in range(tx['Y'] + lift - TILE_SIZE, rx['Y'] + lift + 1)]
    content = entries(count, tx, lift - TILE_SIZE) + edge + entries(row, rx, lift)
    board = dict(row, T='Foundation_L3' if wide else 'Foundation_1x2', R=3 if wide else 1,
                 B=dict(row['B'], Entries=content))
    inputs = {key: (0, move(point, lift)) for key, (_, point) in row_ports['inputs'].items() if key != 'remaining'}
    inputs['count'] = (0, move(count_ports['inputs']['count'][1], lift - TILE_SIZE))
    outputs = {key: (0, move(point, lift)) for key, (_, point) in row_ports['outputs'].items()}
    return {**row_bp, 'BP': dict(row_bp['BP'], Entries=[board])}, {'inputs': inputs, 'outputs': outputs}


def build_readout(*, merge_counts=False):
    """四列在相邻竖向条带消费数字，按目标的原层号发布五行。"""
    encoder = _count_board()
    templates = {(q, last): _cell_board(q, last) for q in _COLS for last in (False, True)}
    x_sites = (0, 1, 3, 4)
    components = {} if merge_counts else {f'count{q}': (*encoder, (x, 0)) for q, x in enumerate(x_sites)}
    links = []
    for z in range(5):
        for q, x in enumerate(x_sites):
            name = f'row{z}q{q}'
            template = templates[q, z == 4]
            if merge_counts and z == 0:
                template = _merge_count(encoder, template, q % 2 == 1)
                components[name] = (*template, (x, q % 2))
            else:
                components[name] = (*template, (x, z + 1))
                earlier = f'row{z-1}q{q}' if z else f'count{q}'
                links.append((earlier, 'remaining', name, 'remaining'))
            if q:
                neighbor = f'row{z}q{q-1}'
                links.extend((neighbor, field, name, field) for field in template[1]['inputs']
                             if field not in ('remaining', 'count'))
    bp, report = join_components(components, links)
    report['inputs'] = {f'target{z}': report['inputs'][f'row{z}q0_target'] for z in range(5)} | {
        f'count{q}': report['inputs'][f'row0q{q}_count' if merge_counts else f'count{q}_count'] for q in _COLS
    }
    report['outputs'] = {f'candidate{z}': report['outputs'][f'row{z}q3_candidate'] for z in range(5)}
    report.update(component='s-predecessor-readout', rows='bottom_to_top', count_range=[0, 5],
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成有线 S 前态原色行提取')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build_readout(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
