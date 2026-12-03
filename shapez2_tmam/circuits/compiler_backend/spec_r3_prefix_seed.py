"""共享前缀的含晶种子与五原层高度递推。"""

from ...synthesis.physics import Rules
from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq, _lt, _seed_material, _seed_restore, _seed_update
from .ported_direct_root import _inputs
from .spec_r3_half_words import _peel
from .spec_r3_prefix import HEIGHTS, height_advance, pair_prepare


def _marker(tag):
    return Literal(Rules(4, 5).parse(tag + '------'))


def _crystal_height(circuit, markers):
    result = Literal(0)
    for z, value in enumerate(markers, start=1):
        result = _choose(circuit, _eq(circuit, value, _marker('Wu')), Literal(z), result)
    return result


def seed_pair(circuit, left, right, left_h, right_h):
    """给定两列原词及各自最高晶层，求各列强制保留高度。"""
    swap = _lt(circuit, right_h, left_h)
    state = {'low': _choose(circuit, swap, right, left), 'high': _choose(circuit, swap, left, right),
             'required': _choose(circuit, swap, right_h, left_h), 'ceiling': _choose(circuit, swap, left_h, right_h),
             'candidate': Literal(-1), 'supported': Literal(0), 'swap': swap}
    for level in range(5, 0, -1):
        material = _seed_material(circuit, state, level == 1)
        state = state | {key: material[key] for key in ('low', 'high')} | _seed_update(circuit, state | material, level)
    return _seed_restore(circuit, state)


def _layer_flags(n, cell, lower, height, level):
    """从列词的四态编码读取一角，与前缀扫描支撑标记同义。"""
    circuit = n.circuit
    ordinary = _eq(circuit, cell, _marker('Ru'))
    supported = n.const(1) if lower is None else n.not_(_eq(circuit, lower, _marker('Cu')))
    loose = n.not_(supported)
    return {'loose': n.and_(ordinary, loose), 'anchor': n.and_(ordinary, supported),
            'pin': n.and_(_eq(circuit, cell, _marker('Su')), loose), 'crystal': _eq(circuit, cell, _marker('Wu')),
            'kept': circuit.add('LogicGateCompare', height, level, config='Ag==')}


def prefix_heights_circuit(*, start=0):
    """五层精确前缀高度门网。调用方提供四列 A 和无晶时的 K 判定。

    四个词各有五层 Cu/Ru/Su/Wu 材料标记。failed 为 1 时忽略高度出口。
    optional_top 仅在五号层禁止强制追加，保留配对锚点和松散格校验。
    """
    if start not in (0, 1):
        raise ValueError('切向须为 0 或 1')
    circuit = Circuit()
    n = CornerProgram(circuit)
    inputs = _inputs(circuit, (*(f'word{q}' for q in range(4)), 'optional_top', 'columns_a', 'in_k'))
    words = tuple(inputs[f'word{q}'] for q in range(4))
    markers = tuple(_peel(circuit, word) for word in words)
    crystal_heights = tuple(_crystal_height(circuit, row) for row in markers)
    has_crystal = n.or_(*(n.not_(_eq(circuit, h, Literal(0))) for h in crystal_heights))
    pairs = tuple(((start + i) % 4, (start + i + 1) % 4) for i in (0, 2))
    seeded = {}
    for q, mate in pairs:
        seed = seed_pair(circuit, words[q], words[mate], crystal_heights[q], crystal_heights[mate])
        seeded.update({q: seed['left'], mate: seed['right']})
    heights = tuple(seeded[q] for q in range(4))
    failed = [n.not_(inputs['columns_a']), n.and_(n.not_(inputs['in_k']), n.not_(has_crystal))]
    failed.extend(_lt(circuit, h, Literal(0)) for h in heights)
    partners = {q: mate for row in pairs for q, mate in (row, row[::-1])}
    for z in reversed(range(5)):
        level = Literal(z + 1)
        raw = tuple(_layer_flags(n, row[z], row[z - 1] if z else None, h, level)
                    for row, h in zip(markers, heights, strict=True))
        fields = tuple(pair_prepare(n, raw[q], raw[partners[q]]) for q in range(4))
        optional = inputs['optional_top'] if z == 4 else n.const(0)
        updates = tuple(height_advance(n, fields[q], fields[(q + 1) % 4], fields[(q + 2) % 4],
                                       fields[q - 1], heights[q], level, optional) for q in range(4))
        heights = tuple(h for h, _ in updates)
        failed.extend(n.and_(has_crystal, flag) for _, flag in updates)
    outputs = {name: _choose(circuit, has_crystal, height, Literal(1))
               for name, height in zip(HEIGHTS, heights, strict=True)}
    return circuit, inputs, outputs | {'failed': n.or_(*failed)}
