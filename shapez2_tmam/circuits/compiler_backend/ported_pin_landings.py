"""定长非晶序列的同列配对、越晶检查和同层移动块检查。"""

import argparse
from dataclasses import dataclass
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Literal, Ref
from ..foundations import TILE_SIZE, rotate_cell
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_closure_logic import _choose, _eq, _gate, _model, _rotate, _split
from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_kg_support import _CRYSTAL, _EMPTY, _PIN, _marks, _occupied, _place
from .ported_layout import Notch
from .ported_replay import BatchReplay

_RULES = Rules()
_HEIGHT_CODES = ('Cu', 'Cr', 'Cg', 'Cb', 'Cw')
_BARRIERS = tuple(Literal(_RULES.parse('Ru' * z + 'Cu' * (4 - z))) for z in range(5))
_COLORS = tuple(Literal('color:' + code[1]) for code in _HEIGHT_CODES)
_TOKENS = tuple(tuple(Literal(_RULES.parse(f'------{kind}{code[1]}')) for kind in 'CS') for code in _HEIGHT_CODES)
_ROUND = Literal(_RULES.parse('Cu------'))
_SQUARE = Literal(_RULES.parse('Su------'))
_RECT = Literal(_RULES.parse('Ru------'))
_FIXED_MARK = Literal(_RULES.parse('Ru----Cu'))
_BLANK_MARK = Literal(_RULES.parse('------Cu'))
_PACKED = ('queue', 'barriers', 'obstacle', 'present')
_POP_STATE = ('queue', 'barriers')


def _append(c, word, row):
    """在同列有占位标记的两行之间追加；空输入从旁路返回。"""
    stacked = _gate(c, 'If', c.add('VirtualStacker', word, row), _occupied(c, word))
    left = _gate(c, 'If', word, _eq(c, row, _EMPTY))
    right = _gate(c, 'If', row, _eq(c, word, _EMPTY))
    c.aliases.append((stacked, left, right))
    return stacked


def _cell(c, row, ground=False):
    part = c.add('VirtualAnalyzer', row)
    pin = _eq(c, part, _PIN)
    crystal = _eq(c, part, _CRYSTAL)
    present = _occupied(c, part)
    label = c.add('VirtualPainter', part, Ref(part.node, 1))
    label = _gate(c, 'If', label, CornerProgram(c).not_(crystal))
    if not ground:
        c.aliases.append((label, _gate(c, 'If', _PIN, pin)))
    return label, _occupied(c, label), present, crystal, pin


def _target_step(c, p, level):
    """按目标高度追加非晶格，并为源层保存最近的晶体挡位。"""
    label, _, present, crystal, pin = _cell(c, p['target'], ground=level == 0)
    unanchored, anchored = _TOKENS[level]
    tag = anchored if not level else _choose(c, p['present'], anchored, unanchored)
    tagged = c.add('VirtualStacker', label, tag)
    if not level:
        floor = _choose(c, pin, _BARRIERS[4], _BARRIERS[0])
        return {'queue': tagged, 'barriers': floor, 'present': present}
    queue = _append(c, p['queue'], tagged)
    prior = _BARRIERS[0] if level == 1 else p['obstacle']
    obstacle = _choose(c, crystal, _BARRIERS[level], prior)
    barriers = c.add('VirtualStacker', p['barriers'], obstacle)
    result = {'queue': queue, 'barriers': barriers}
    if level < 4:
        result.update(obstacle=obstacle, present=present)
    return result


def _pack_target(level, last_column):
    def pack(c, p):
        if level == 1:
            floor = _target_step(c, {'target': p['ground']}, 0)
            result = _target_step(c, floor | {'target': p['target']}, 1)
            if not last_column:
                result['ground'] = _rotate(c, p['ground'], 1)
        else:
            result = _target_step(c, p, level)
        if not last_column:
            result['target'] = _rotate(c, p['target'], 1)
        return result
    return _model(('target', 'ground') if level == 1 else ('target', *_PACKED), pack)


def _pick_source(level, q):
    """先核对来源材料并消费队列，再把选中的目标格交给落点检查。"""
    def pick(c, p):
        net = CornerProgram(c)
        source = p['source']
        source_part = c.add('VirtualAnalyzer', source)
        source_color = Ref(source_part.node, 1)
        pin = _eq(c, source_part, _PIN)
        has_label = net.and_(source_part, c.add('LogicGateCompare', source_part, _CRYSTAL, config='Bg=='))
        rest, picked = _split(c, p['queue'])
        target_part = c.add('VirtualAnalyzer', picked)
        target_color = Ref(target_part.node, 1)
        mismatch = net.or_(c.add('LogicGateCompare', source_part, target_part, config='Bg=='),
                           c.add('LogicGateCompare', source_color, target_color, config='Bg=='))
        ok = net.not_(net.and_(has_label, mismatch))
        tagged = _gate(c, 'If', _rotate(c, picked, 3), has_label)
        part = c.add('VirtualAnalyzer', tagged)
        tag = Ref(part.node, 1)
        stopped = _eq(c, tag, _COLORS[level + 1])
        anchored = _eq(c, part, _SQUARE)
        unsupported_pin = net.and_(pin, net.not_(stopped), net.not_(anchored))
        ok = net.and_(ok, net.not_(unsupported_pin))
        result = {'picked': tagged, 'pin': pin}
        if level:
            result['queue'] = _choose(c, has_label, rest, p['queue'])
        else:
            result['occupied'] = _occupied(c, source_part)
            consumed = net.or_(has_label, _eq(c, p['queue'], _EMPTY))
            ok = net.and_(ok, _eq(c, rest, _EMPTY), consumed)
        if q:
            ok = net.and_(ok, p['previous_column'])
        result['label_ok'] = ok
        if q < 3:
            result['source'] = _rotate(c, source, 1)
        if q:
            result['marks'] = p['marks']
        return result
    side = ('previous_column', 'marks') if q else ()
    return _model(('source', 'queue', *side), pick)


def _check_source(level, q):
    def check(c, p):
        net = CornerProgram(c)
        picked = p['picked']
        tag = Ref(c.add('VirtualAnalyzer', picked).node, 1)
        barriers, barrier = _split(c, p['barriers'])
        low = [_eq(c, tag, color) for color in _COLORS[:min(4, level + 2)]]
        probes = [_gate(c, 'If', _rotate(c, barrier, z), flag) for z, flag in enumerate(low)]
        if level < 3:
            high = (net.and_(tag, net.not_(net.or_(*low))) if level == 0 else
                    net.or_(*(_eq(c, tag, color) for color in _COLORS[level + 2:])))
            probes.append(_gate(c, 'If', _RECT, high))
        c.aliases.append(tuple(probes))
        blocked = _eq(c, c.add('VirtualAnalyzer', probes[0]), _RECT)
        stopped = _eq(c, tag, _COLORS[level + 1])
        ordinary = net.and_(tag, net.not_(stopped), net.not_(p['pin']))
        ok = net.and_(p['label_ok'], net.not_(blocked))
        if level == 0:
            ok = net.and_(ok, _eq(c, p['occupied'], _eq(c, barriers, _BARRIERS[4])))
        # q3 每层对齐，并直接托住 q0 的普通标记，避免标记在堆叠时降到别层。
        fixed = _choose(c, stopped, _FIXED_MARK, _BLANK_MARK)
        marker = _choose(c, ordinary, c.add('VirtualStacker', picked, _BLANK_MARK), fixed)
        if q:
            marker = c.add('VirtualStacker', p['marks'], marker)
        result = {'column_ok': ok, 'marks': marker}
        if level:
            result['barriers'] = barriers
        if q < 3:
            result['source'] = p['source']
        return result
    forward = ('source',) if q < 3 else ()
    ground = ('occupied',) if level == 0 else ()
    return _model(('picked', 'pin', 'label_ok', 'barriers', *ground, *forward, *(('marks',) if q else ())), check)


_FIXED = tuple(f'fixed{q}' for q in range(4))
_ROW_FIELDS = (*_FIXED, 'row_local_ok')
_HALF_FIELDS = ('marks', 'rank2', 'rank3', 'anchor', 'needs_anchor', 'fixed2', 'fixed3', 'column_ok')


def _mark_pair(c, first, second):
    net = CornerProgram(c)
    parts = [c.add('VirtualAnalyzer', row) for row in (first, second)]
    anchors = [_eq(c, part, _SQUARE) for part in parts]
    moving = [net.or_(anchor, _eq(c, part, _ROUND)) for part, anchor in zip(parts, anchors, strict=True)]
    ranks = [_gate(c, 'If', Ref(part.node, 1), move) for part, move in zip(parts, moving, strict=True)]
    fixed = [_eq(c, part, _RECT) for part in parts]
    needs_anchor = net.or_(*(net.and_(move, net.not_(anchor)) for move, anchor in zip(moving, anchors, strict=True)))
    return ranks, fixed, net.or_(*anchors), needs_anchor


def _decode_marks(back):
    def decode(c, p):
        rest, top = _split(c, p['marks'])
        if not back:
            lower, middle = _split(c, rest)
            ranks, fixed, anchor, needs_anchor = _mark_pair(c, middle, top)
            fields = (lower, *ranks, anchor, needs_anchor, *fixed, p['column_ok'])
            return dict(zip(_HALF_FIELDS, fields, strict=True))

        ranks, fixed, anchor, needs_anchor = _mark_pair(c, rest, top)
        net = CornerProgram(c)
        other = [p['rank2'], p['rank3']]
        # 两种奇偶都有移动普通格时，同一层的全部移动普通格组成一块。
        joined = net.and_(net.or_(ranks[0], other[0]), net.or_(ranks[1], other[1]))
        # 颜色相同可共线，颜色冲突会让布尔门读为假。每个颜色取值代表同一落点层号。
        # 奇偶汇总仍需独立读取前两路颜色，因此在汇总口另放两个驱动。
        all_ranks = [_gate(c, 'If', rank, Literal(1)) for rank in (*ranks, *other)]
        c.aliases.append(tuple(all_ranks))
        component_ok = net.and_(all_ranks[0], net.or_(anchor, p['anchor']))
        supported = _choose(c, joined, component_ok, net.not_(net.or_(needs_anchor, p['needs_anchor'])))
        fields = (*fixed, p['fixed2'], p['fixed3'], net.and_(p['column_ok'], supported))
        return dict(zip(_ROW_FIELDS, fields, strict=True))
    return _model(_HALF_FIELDS if back else ('marks', 'column_ok'), decode)


def _row_verdict(level):
    incoming = ('prior_ok',) if level < 3 else ()

    def check(c, p):
        ok = CornerProgram(c).and_(p['row_local_ok'], *(p[name] for name in incoming))
        return {'row_ok': ok, 'stationary': _marks(c, [p[name] for name in _FIXED])}
    return _model((*_ROW_FIELDS, *incoming), check)


_LANES = ((4, 0), (8, 1), (11, 2), (13, 0))
_VERTICAL = dict(zip(_PACKED, ((8, 0), (28, 0), (29, 0), (30, 0)), strict=True))
_SIDE = {'source': (8, 0), 'target': (8, 0), 'ground': (9, 0),
         'previous_column': (9, 0), 'column_ok': (9, 0),
         'picked': (10, 0), 'pin': (10, 2), 'occupied': (8, 2), 'label_ok': (9, 2), 'marks': (8, 1)}

_LOW_LANES = ((3, 0), (6, 1), (9, 0), (11, 1))
_OFFSET_LANES = ((3, 2), (8, 0), (9, 1), (12, 2))


@dataclass(frozen=True)
class _Placement:
    lanes: tuple[tuple[int, int], ...] = _LANES
    stride: int = 3
    front: int = 3
    rotate: int = 0
    frontier: bool = True


_DEFAULT = _Placement()
_PACK_GROUND = (
    _Placement(((4, 0), (7, 1), (10, 2), (13, 0)), 2),
    _Placement(_LOW_LANES, 1, 1, rotate=2),
)
_PICK_GROUND = {
    0: _Placement(stride=1, front=1, rotate=1),
    1: _Placement(rotate=3),
    3: _Placement(_LOW_LANES, 2),
}
_PICK_UPPER = {0: _DEFAULT, 1: _Placement(rotate=2, frontier=False), 3: _Placement(frontier=False)}
_CHECK_LAYOUT = (
    {0: _Placement(rotate=2), 1: _Placement(frontier=False),
     3: _Placement(stride=1, front=1, rotate=2, frontier=False)},
    {0: _Placement(_OFFSET_LANES, 1, 1, rotate=1), 1: _Placement(_OFFSET_LANES, 1, 1, rotate=1), 3: _DEFAULT},
    {0: _Placement(rotate=3), 1: _Placement(stride=1, front=1, rotate=1), 3: _Placement(stride=2)},
    {0: _Placement(rotate=1), 1: _Placement(_OFFSET_LANES, 1, 1, rotate=1), 3: _DEFAULT},
)


def _vertical(name, side):
    x, level = _VERTICAL[name]
    return Notch(x, 2 if side == 'N' else 17, level, side)


def _route(model, inputs, outputs, width, roots, placement):
    nets = tuple(model.outputs[name] for name in roots)
    model.lane_nets = model.parallel_frontier(nets) if placement.frontier else nets
    turn = placement.rotate

    def ports(items, side):
        result = {}
        for name, port in items.items():
            if not isinstance(port, Notch):
                y, z = port
                port = Notch(2 if side == 'W' else width * TILE_SIZE - 3, y, z, side)
            x, y = (rotate_cell(port.x, port.y, -turn % 4) if width == 1 else
                    (width * TILE_SIZE - 1 - port.x, TILE_SIZE - 1 - port.y))
            edge = 'ESWN'[('ESWN'.index(port.side) - turn) % 4]
            result[name] = Notch(x, y, port.level, edge)
        return result

    # 1×2 的旋转样式只有 180°，物理宽度不变。
    if turn:
        inputs, outputs = ports(inputs, 'W'), ports(outputs, 'E')
    board = _place(model, inputs, outputs, width=width, lanes=placement.lanes, stride=placement.stride,
                   front=placement.front, aligned=False)
    return orient(board, turn) if turn else board


def _pack_board(level, q):
    model = _pack_target(level, q == 3)
    ins = {name: _SIDE[name] if name in ('target', 'ground') else _vertical(name, 'N') for name in model.inputs}
    outs = {name: _SIDE[name] if name in ('target', 'ground') else _vertical(name, 'S') for name in model.outputs}
    placement = _PACK_GROUND[q == 3] if level == 1 else _DEFAULT
    return _route(model, ins, outs, 2, ('queue', 'barriers'), placement)


def _source_board(level, q, picker):
    model = _pick_source(level, q) if picker else _check_source(level, q)

    def port(name, side):
        if name in _POP_STATE:
            notch = _vertical(name, side)
            return Notch(notch.x % TILE_SIZE, notch.y, notch.level, side)
        return _SIDE[name]

    ins = {name: port(name, 'N') for name in model.inputs}
    outs = {name: port(name, 'S') for name in model.outputs}
    roots = ('label_ok', 'picked') if picker else ('column_ok', 'marks')
    placement = (_PICK_GROUND if level == 0 else _PICK_UPPER)[q] if picker else _CHECK_LAYOUT[level][q]
    try:
        return _route(model, ins, outs, 2 if q == 3 and not picker else 1, roots, placement)
    except ValueError as error:
        role = '材料配对' if picker else '落点检查'
        raise ValueError(f'第 {level} 层 q{q} 的{role}未布通：{error}') from error


_MARK_SEAM = dict(zip(_ROW_FIELDS, ((8, 1), (9, 1), (10, 1), (11, 1), (9, 0)), strict=True))


def _decoder_boards():
    first = _decode_marks(False)
    last = _decode_marks(True)
    seam = dict(zip(_HALF_FIELDS, ((8, 0), (9, 0), (10, 0), (11, 0), (8, 1), (10, 1), (11, 1), (9, 1)), strict=True))
    return (_route(first, {name: _SIDE[name] for name in first.inputs}, seam, 1, ('rank2', 'rank3'), _Placement(rotate=1)),
            _route(last, seam, _MARK_SEAM, 2, ('row_local_ok',), _Placement(_OFFSET_LANES, 2, frontier=False)))


def _row_board(level):
    check = _row_verdict(level)
    ins = {name: Notch(8, 2, 0, 'N') if name == 'prior_ok' else _MARK_SEAM[name] for name in check.inputs}
    out = {'row_ok': Notch(8, 17, 0, 'S'), 'stationary': (10, 0)}
    return _route(check, ins, out, 1, tuple(out), _Placement(_LOW_LANES, 1, 1))


def build():
    parts, links = {}, []
    for z in range(1, 5):
        shared = _pack_board(z, 0)
        for q in range(4):
            here = f'target{z}q{q}'
            part = _pack_board(z, q) if q == 3 else shared
            parts[here] = (*part, (2*q, z-1))
            if q:
                links.extend((f'target{z}q{q-1}', name, here, name) for name in ('target', 'ground') if name in part[1]['inputs'])
            if z > 1:
                links.extend((f'target{z-1}q{q}', name, here, name) for name in _PACKED)
    front, back = _decoder_boards()
    for y, z in enumerate(range(3, -1, -1), 4):
        decode, mix, verdict = f'decode{z}', f'mix{z}', f'row{z}'
        checked = _row_board(z)
        parts.update({decode: (*front, (9, y)), mix: (*back, (10, y)), verdict: (*checked, (12, y))})
        links.extend((decode, name, mix, name) for name in _HALF_FIELDS)
        links.extend((mix, name, verdict, name) for name in _ROW_FIELDS)
        shared = (_source_board(z, 1, True), _source_board(z, 1, False))
        for q in range(4):
            picker, check = f'source{z}q{q}', f'check{z}q{q}'
            pick_part, check_part = shared if q in (1, 2) else (
                _source_board(z, q, True), _source_board(z, q, False),
            )
            parts[picker] = (*pick_part, (2*q, y))
            parts[check] = (*check_part, (2*q+1, y))
            prior_pick = f'target4q{q}' if z == 3 else f'source{z+1}q{q}'
            prior_check = prior_pick if z == 3 else f'check{z+1}q{q}'
            links.append((prior_pick, 'queue', picker, 'queue'))
            links.extend((prior_check if name == 'barriers' else picker, name, check, name) for name in check_part[1]['inputs'])
            if q:
                left = f'check{z}q{q-1}'
                links.append((left, 'source', picker, 'source'))
                links.append((left, 'marks', picker, 'marks'))
                links.append((left, 'column_ok', picker, 'previous_column'))
        right = f'check{z}q3'
        links.extend((right, name, decode, name) for name in ('marks', 'column_ok'))
        if z < 3:
            links.append((f'row{z+1}', 'row_ok', verdict, 'prior_ok'))
    bp, report = join_components(parts, links)
    ins, outs = report['inputs'], report['outputs']
    report['inputs'] = {'target0': ins['target1q0_ground']} | {
        f'{kind}{z}': ins[f'{kind}{z}q0_{kind}'] for kind, levels in (('source', range(4)), ('target', range(1, 5)))
        for z in levels
    }
    report['outputs'] = {'landing_ok': outs['row0_row_ok']} | {
        f'stationary{z}': outs[f'row{z}_stationary'] for z in range(4)
    }
    report.update(rows='bottom_to_top', stationary_rows='Cu for stationary non-crystal cells, otherwise empty',
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线顶针落点筛选')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
