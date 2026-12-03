"""保留高度投影与单层前缀闭包的三层切片。"""

from functools import cache

from ...synthesis.physics import Rules
from ..circuit import Circuit, Literal, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_pack import Instance, compile_cell

HEIGHTS = tuple(f'h{q}' for q in range(4))
_MARKERS = ('Cu', 'Ru', 'Su', 'P-')
_FLAGS = ('loose', 'anchor', 'pin', 'crystal')


def height_decode(circuit, height, marker, level):
    """按前缀支撑编码读取本列材料和已保留位。"""
    parse = Rules(4, 5).parse
    fields = {
        name: circuit.add('LogicGateCompare', marker, Literal(parse(tag + '------')), config='AQ==')
        for name, tag in zip(_FLAGS, _MARKERS, strict=True)
    }
    return fields | {'kept': circuit.add('LogicGateCompare', height, level, config='Ag==')}


def pair_prepare(n, own, partner):
    """本列的锚点影响本轮各角的追加判定，配对报告分开保留。"""
    # 同一状态既不会是松散格又是锚点，因此两列更新不需要串行。
    anchor = n.and_(n.not_(own['kept']), own['anchor'], partner['loose'], partner['kept'])
    pending = n.not_(n.or_(anchor, own['kept']))
    return {
        'raise': anchor,
        'kept': own['kept'],
        'missing': n.and_(own['loose'], n.not_(n.or_(partner['anchor'], partner['crystal']))),
        **{name: n.and_(own[name], pending) for name in _FLAGS[:3]},
    }


def _needed(n, own, near, far, other):
    near_anchor = n.or_(near['anchor'], other['anchor'])
    bridge = n.or_(near['loose'], other['loose'])
    supported = n.or_(near_anchor, n.and_(far['anchor'], bridge))
    return n.or_(own['pin'], n.and_(own['loose'], n.not_(supported)))


def _update_height(n, own, needed, height, level, optional):
    changed = n.or_(own['raise'], n.and_(needed, n.not_(optional)))
    reached = n.or_(own['kept'], changed)
    return _choose(n.circuit, changed, level, height), n.and_(reached, own['missing'])


def height_advance(n, own, near, far, other, height, level, optional):
    """从同一个锚点快照推进本列，并检查本层已有的松散占位。"""
    return _update_height(n, own, _needed(n, own, near, far, other), height, level, optional)


@cache
def _keep_masks():
    """每角独立发出一个普通标记，供 Hybrid 的空角判定读取。"""
    circuit = Circuit()
    inputs = _inputs(circuit, (*HEIGHTS, 'level'))
    stencil = BusStencil((15, 5))
    rules = Rules(4, 5)
    output = {}
    lanes = ((0, 0), (0, 1), (0, 2), (8, 2))
    level = inputs['level']
    for q, (x, z) in enumerate(lanes):
        height = inputs[f'h{q}']
        tag = rules.rotate(rules.parse('Cu------'), q)
        opaque = circuit.add('ConstantSignal', config=constant(tag))
        kept = circuit.add('LogicGateCompare', height, level, config='Ag==')
        masked = circuit.add('LogicGateIf', opaque, kept)
        stencil.gate(circuit, kept.node, (x + 2, 1, z))
        stencil.gate(circuit, opaque.node, (x + 3, 2, z))
        stencil.gate(circuit, masked.node, (x + 4, 2, z))
        stencil.pad(f'h{q}', height, (x, 0, z), 3 if q == 3 else 2)
        stencil.trace(height, (x, 0, z), (x + 2, 0, z))
        stencil.board.wire((x + 2, 0, z), height, 1)
        stencil.trace(level, (x + 2, 2, z), (x + 2, 3, z))
        stencil.board.wire((x + 2, 2, z), level, 3)
        stencil.trace(kept, (x + 3, 1, z), (x + 4, 1, z))
        stencil.board.wire((x + 3, 1, z), kept, 2)
        stencil.board.wire((x + 4, 1, z), kept, 1)
        stencil.trace(masked, (x + 5, 2, z), (x + 6, 2, z))
        stencil.board.wire((x + 5, 2, z), masked, 2)
        stencil.pad(f'mask{q}', masked, (x + 6, 2, z), 0)
        output[f'mask{q}'] = masked
    for z in (0, 1):
        stencil.trace(level, (2, 3, z), (5, 3, z))
        stencil.board.wire((5, 3, z), level, 0)
    stencil.via(6, 3, 0, 0)
    stencil.trace(level, (5, 3, 1), (5, 4, 1), (6, 4, 1))
    stencil.board.wire((6, 4, 1), level, 0)
    stencil.via(7, 4, 1, 0)
    stencil.board.wire((6, 4, 2), level, 0)
    stencil.trace(level, (6, 4, 2), (6, 3, 2))
    stencil.trace(level, (2, 3, 2), (14, 3, 2))
    stencil.pad('level', level, (14, 3, 2), 0)
    return stencil.finish(circuit, inputs, output)


def _nullable_pair(circuit, left, right):
    n = CornerProgram(circuit)
    stacked = circuit.add('VirtualStacker', left, right)
    only_left = circuit.add('LogicGateIf', left, n.not_(right))
    only_right = circuit.add('LogicGateIf', right, n.not_(left))
    circuit.aliases.append((stacked, only_left, only_right))
    return stacked


@cache
def _mask_join():
    circuit = Circuit()
    inputs = _inputs(circuit, ('left', 'right'))
    return compile_cell(circuit, inputs, {'value': _nullable_pair(circuit, *inputs.values())}, size=(6, 5))


def retained_tiles(heights, level, *, page, x, y):
    """投影任意原层的保留标记，三层分别承载独立角的比较。"""
    masks = Instance('prefix_mask', _keep_masks(), dict(zip(HEIGHTS, heights, strict=True)) | {'level': level})
    left, right = (Instance(f'mask_side{side}', _mask_join(),
                            {'left': f'prefix_mask.mask{2 * side}', 'right': f'prefix_mask.mask{2 * side + 1}'})
                   for side in range(2))
    join = Instance('prefix_projection', _mask_join(), {'left': 'mask_side0.value', 'right': 'mask_side1.value'})
    return ((masks, page, x, y), (left, page, x + 17, y), (right, page, x + 17, y + 6),
            (join, page, x + 25, y + 3))


@cache
def _decode_band(*, feedback_safe=False, fields=(*_FLAGS, 'kept')):
    circuit = Circuit()
    inputs = _inputs(circuit, ('height', 'marker', 'level'))
    facing = {'loose': (1, 0), 'anchor': (3, 1), 'pin': (5, 2), 'kept': (6, 1), 'crystal': (6, 0)}
    values = height_decode(circuit, *inputs.values())
    return compile_cell(circuit, inputs, {name: values[name] for name in fields}, size=(11, 7),
                        facing={name: facing[name] for name in fields}, feedback_safe=feedback_safe)


@cache
def _pair_band():
    circuit = Circuit()
    args = (*_FLAGS, 'kept')
    inputs = _inputs(circuit, (*args[:3], 'kept', *(f'other_{name}' for name in ('loose', 'anchor', 'crystal', 'kept'))))
    partner = {name: inputs[f'other_{name}'] for name in ('loose', 'anchor', 'crystal', 'kept')}
    prepared = pair_prepare(CornerProgram(circuit), inputs, partner)
    outputs = {f'next_{name}': prepared[name] for name in ('loose', 'anchor', 'pin', 'raise', 'missing')}
    facing = {'loose': (1, 0), 'anchor': (3, 1), 'pin': (5, 2), 'kept': (6, 1),
              'other_loose': (4, 0, 'N'), 'other_anchor': (7, 1, 'N'),
              'other_crystal': (4, 2, 'N'), 'other_kept': (5, 1, 'S'),
              'next_loose': (2, 1), 'next_anchor': (3, 0), 'next_pin': (5, 2),
              'next_raise': (5, 1), 'next_missing': (6, 0)}
    return compile_cell(circuit, inputs, outputs, size=(15, 7), facing=facing)


@cache
def _advance_band():
    """邻侧锚点在 L0 汇合，远侧经 L1 桥接，单次落回本列判定。"""
    circuit = Circuit()
    pins = ('loose', 'pin', 'near_loose', 'near_anchor', 'far_anchor', 'other_loose', 'other_anchor')
    inputs = _inputs(circuit, pins)
    stencil = BusStencil((16, 7))

    def gate(action, site, *args):
        value = circuit.add('LogicGate' + action, *args)
        stencil.gate(circuit, value.node, site)
        return value

    def boundary(name, first, last, out, direction):
        value = inputs[name]
        stencil.pad(name, value, first, out)
        stencil.trace(value, first, last)
        stencil.board.wire(last, value, direction)
        return value

    def line(value, *points, start=2, end):
        stencil.trace(value, *points)
        stencil.board.wire(points[0], value, start)
        stencil.board.wire(points[-1], value, end)

    sides = []
    for z, state in enumerate(('anchor', 'loose')):
        upper = boundary(f'near_{state}', (0, 2, z), (2, 2, z), 2, 1)
        lower = boundary(f'other_{state}', (0, 4, z), (2, 4, z), 2, 3)
        sides.append(gate('Or', (2, 3, z), upper, lower))
    anchor, bridge = sides
    far = boundary('far_anchor', (5, 6, 1), (5, 4, 1), 1, 3)
    line(bridge, (3, 3, 1), (4, 3, 1), (4, 2, 1), (5, 2, 1), end=1)
    far_bridge = gate('And', (5, 3, 1), bridge, far)
    stencil.board.wire((6, 3, 1), far_bridge, 2)
    stencil.board.wire((6, 3, 1), far_bridge, 0)
    stencil.via(7, 3, 0, 0)
    line(anchor, (3, 3, 0), (4, 3, 0), (4, 2, 0), (9, 2, 0), end=1)
    line(far_bridge, (6, 3, 0), (6, 4, 0), (9, 4, 0), start=0, end=3)
    supported = gate('Or', (9, 3, 0), anchor, far_bridge)
    unsupported = gate('Not', (10, 3, 0), supported)
    loose = boundary('loose', (12, 6, 0), (12, 4, 0), 1, 3)
    line(unsupported, (11, 3, 0), (11, 2, 0), (12, 2, 0), end=1)
    loose = gate('And', (12, 3, 0), unsupported, loose)
    pin = boundary('pin', (14, 0, 0), (14, 2, 0), 3, 1)
    line(loose, (13, 3, 0), (13, 4, 0), (14, 4, 0), end=3)
    needed = gate('Or', (14, 3, 0), pin, loose)
    stencil.board.wire((15, 3, 0), needed, 2)
    stencil.pad('needed', needed, (15, 3, 0), 0)
    return stencil.finish(circuit, inputs, {'needed': needed})


@cache
def _commit_band(*, feedback_safe=False):
    circuit = Circuit()
    inputs = _inputs(circuit, ('raise', 'kept', 'missing', 'needed', 'height', 'level', 'optional'))
    height, failed = _update_height(CornerProgram(circuit), inputs, inputs['needed'], inputs['height'],
                                   inputs['level'], inputs['optional'])
    return compile_cell(circuit, inputs, {'next_height': height, 'failed': failed}, size=(15, 7), facing={
        'height': (5, 2, 'S'), 'level': (9, 0, 'N'), 'optional': (8, 1, 'S'),
        'next_height': (3, 2), 'failed': (6, 1),
    }, feedback_safe=feedback_safe)


PREFIX_LANE_INPUTS = ('height', 'marker', 'level', 'optional', 'partner_loose', 'partner_anchor',
                      'partner_crystal', 'partner_kept', 'near_loose', 'near_anchor', 'far_anchor',
                      'other_loose', 'other_anchor')


def prefix_lane_tiles(links, *, page, x, y):
    """一个象限的一次高度推进。邻侧输入读本轮锚点更新后的追加标志。"""
    decode = Instance('prefix_decode', _decode_band(), {name: links[name] for name in ('height', 'marker', 'level')})
    own = {name: f'prefix_decode.{name}' for name in ('loose', 'anchor', 'pin', 'kept')}
    partner = {f'other_{name}': links[f'partner_{name}'] for name in ('loose', 'anchor', 'crystal', 'kept')}
    pair = Instance('prefix_pair', _pair_band(), own | partner)
    neighbors = {name: links[name] for name in ('near_loose', 'near_anchor', 'far_anchor', 'other_loose', 'other_anchor')}
    advance = Instance('prefix_advance', _advance_band(), neighbors | {
        name: f'prefix_pair.next_{name}' for name in ('loose', 'pin')
    })
    commit = Instance('prefix_commit', _commit_band(), {
        **{name: links[name] for name in ('level', 'height', 'optional')},
        'raise': 'prefix_pair.next_raise', 'missing': 'prefix_pair.next_missing', 'kept': own['kept'],
        'needed': 'prefix_advance.needed',
    })
    return ((decode, page, x, y), (pair, page, x + 13, y), (advance, page, x + 31, y), (commit, page, x + 50, y))
