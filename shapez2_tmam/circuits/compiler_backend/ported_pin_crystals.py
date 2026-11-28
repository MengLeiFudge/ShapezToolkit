"""四象限五层顶破删除与同色晶体保留的前馈网表。"""

import argparse
from pathlib import Path

from ..circuit import Literal, Ref
from ..half_circuit import _combine
from . import _write_blueprint
from .ported_closure_logic import _eq, _gate, _lt, _model
from .ported_floor_wires import orient
from .ported_join import join_components
from .ported_kg_support import _CRYSTAL, _any, _marks, _place, _spread
from .ported_layout import Notch
from .ported_replay import BatchReplay
from .ported_support_scan import _decode

_CELLS = tuple(f'c{q}' for q in range(4))
_DOWN = tuple(f'd{q}' for q in range(4))
_UP = tuple(f'u{q}' for q in range(4))


def _mask_bits(c, mask, quadrants):
    # 相邻门槛之间是连续的同值区间。共享各位使用的门槛比较。
    boundaries = {i: _lt(c, mask, Literal(i)) for i in range(1, 16)}
    return [_gate(c, 'Not', _combine(c, 'LogicGateXOr', [boundaries[i] for i in range(1 << q, 16, 1 << q)]))
            for q in quadrants]


def _cap_bits(back):
    def make(c, p):
        quadrants = (2, 3) if back else (0, 1)
        decoded = {f'd{q}': b for q, b in zip(quadrants, _mask_bits(c, p['mask'], quadrants), strict=True)}
        return decoded | ({name: p[name] for name in _DOWN[:2]} if back else {'mask': p['mask']})
    return _model(('mask', *_DOWN[:2]) if back else ('mask',), make)


def _down(bottom):
    def make(c, p):
        material = [_eq(c, part, _CRYSTAL) for part in _decode(c, p['source'])]
        seed = [_gate(c, 'And', bit, p[name]) for bit, name in zip(material, _UP, strict=True)]
        reach = _spread(c, material, seed)
        return (dict(zip(_DOWN, reach, strict=True))
                | ({} if bottom else dict(zip(_CELLS, material, strict=True)))
                | ({} if bottom else {f'next{q}': value for q, value in enumerate(reach)})
                | {'source': p['source']})
    return _model(('source', *_UP), make)


def _up(bottom, top):
    def make(c, p):
        reach = [p[name] for name in _DOWN]
        if not bottom:
            # 单向扫描未到达的第二个分量只有一个相对象限，向上补全只查同列。
            reach = [_gate(c, 'Or', d, _gate(c, 'And', p[material], p[below]))
                     for d, material, below in zip(reach, _CELLS, _UP, strict=True)]
        return (({} if top else dict(zip(_UP, reach, strict=True)))
                | dict(zip(_DOWN, reach, strict=True)) | {'source': p['source']})
    return _model(('source', *_DOWN, *(() if bottom else (*_CELLS, *_UP))), make)


def _pack():
    return _model(('source', *_DOWN), lambda c, p: {'source': p['source'],
                                                    'deleted': _marks(c, [p[name] for name in _DOWN])})


def _retained():
    def make(c, p):
        source = _decode(c, p['source'])
        target = _decode(c, p['target'])
        deleted = _decode(c, p['deleted'])
        flags = []
        for q in range(4):
            s, t, d = source[q], target[q], deleted[q]
            same = _eq(c, Ref(s.node, 1), Ref(t.node, 1))
            kept = _gate(c, 'And', _eq(c, d, Literal(None)), _eq(c, s, _CRYSTAL))
            flag = _gate(c, 'Or', _gate(c, 'Not', _eq(c, t, _CRYSTAL)), _gate(c, 'And', kept, same))
            flags.append(flag)
        ok = p['previous']
        for flag in flags:
            ok = _gate(c, 'And', ok, flag)
        return {'passed': ok, 'deleted': p['deleted']}
    return _model(('source', 'target', 'deleted', 'previous'), make)


def _ground():
    return _model(('target',), lambda c, p: {'passed': _gate(c, 'Not', _any(c, [
        _eq(c, part, _CRYSTAL) for part in _decode(c, p['target'])]))})


_D_LANES = ((3, 0), (6, 1), (9, 0), (11, 1))
_DOWN_SEAM = dict(zip(_DOWN, ((9, 0), (10, 0), (11, 0), (8, 1)), strict=True))
_MATERIAL_SEAM = dict(zip(_CELLS, ((9, 1), (10, 1), (11, 1), (8, 2)), strict=True))
_PACKED = {'source': (8, 0), 'deleted': (9, 0)}


def _edge(names, side, *, x=8):
    return {name: Notch(x + i % 4, 2 if side == 'N' else 17, i // 4, side) for i, name in enumerate(names)}


_MASK_SEAM = {'mask': (8, 0), 'd0': (9, 0), 'd1': (10, 0)}


def _mask_low():
    low = _cap_bits(False)
    low.lane_nets = tuple(low.outputs[name] for name in _DOWN[:2])
    return _place(low, {'mask': (8, 0)}, _MASK_SEAM, width=2, lanes=((5, 0), (11, 1), (10, 0), (11, 2)),
                  stride=4, front=3, aligned=False, budget=550)


def _mask_layout():
    first = orient(_mask_low(), 2)
    ins = {name: Notch(17, 19 - y, z, 'E') for name, (y, z) in _MASK_SEAM.items()}
    second = _place(_cap_bits(True), ins, _edge(_DOWN, 'S'), lanes=_D_LANES, stride=3, front=1, budget=350)
    return first, second


def _layout_rows():
    down_in = {'source': (8, 0)} | _edge(_UP, 'N')
    down_out = {'source': (8, 0)} | _DOWN_SEAM
    back = down_out | _MATERIAL_SEAM | _edge(tuple(f'next{q}' for q in range(4)), 'S')
    down = [_down(z == 0) for z in range(2)]
    for model in down:
        model.lane_nets = tuple(model.outputs[name] for name in _DOWN)
    lanes = ((4, 0), (8, 1), (11, 2), (13, 0))
    low = _place(down[0], down_in, down_out, width=2, lanes=lanes, stride=2, front=1, budget=650)
    high = _place(down[1], down_in, back, width=2, lanes=lanes, stride=3, front=3, budget=1300)

    def up(z):
        ins = down_out | ({} if z == 0 else _MATERIAL_SEAM | _edge(_UP, 'S', x=28))
        outs = down_out | ({} if z == 3 else _edge(_UP, 'N', x=28))
        model = _up(z == 0, z == 3)
        model.lane_nets = tuple(model.outputs[name] for name in _DOWN)
        return _place(model, ins, outs, width=2, lanes=_D_LANES, stride=2, front=3, aligned=False, budget=1300)

    packed = _place(_pack(), down_out, _PACKED, lanes=_D_LANES, stride=2, front=3, aligned=False, budget=1300)
    verification = _place(_retained(), _PACKED | {'target': Notch(37, 9, 1, 'E')} | _edge(('previous',), 'S'),
                          {'deleted': (8, 0)} | _edge(('passed',), 'N'), width=2,
                          lanes=((4, 0), (7, 1), (10, 2), (13, 0)), stride=3, front=2, aligned=False, budget=1300)
    ground = _place(_ground(), {'target': Notch(17, 9, 1, 'E')}, _edge(('passed',), 'N'),
                    lanes=lanes, stride=3, front=3, budget=1300)
    return (low, high), (up(0), up(1), up(3)), packed, verification, ground


def build():
    """读四行来源、五行目标和掩码，发布触顶删除行与晶体许可。"""
    first, second = _mask_layout()
    down, up, packed, retained, ground = _layout_rows()
    parts = {'mask_in': (*first, (1, 0)), 'mask': (*second, (0, 0)), 'ground': (*ground, (5, 5))}
    links = [('mask_in', name, 'mask', name) for name in _MASK_SEAM]
    for z in range(4):
        y = 4 - z
        front, return_, pack, check = (f'{prefix}{z}' for prefix in ('down', 'up', 'pack', 'check'))
        parts.update({front: (*down[int(z > 0)], (0, y)), return_: (*up[0 if z == 0 else 2 if z == 3 else 1], (2, y)),
                      pack: (*packed, (4, y)), check: (*retained, (5, y))})
        links.extend((front, name, return_, name) for name in ('source', *_DOWN, *(_CELLS if z else ())))
        links.extend((return_, name, pack, name) for name in ('source', *_DOWN))
        links.extend((pack, name, check, name) for name in _PACKED)
        links.append(('ground' if z == 0 else f'check{z - 1}', 'passed', check, 'previous'))
        for q, (reach_up, reach_down) in enumerate(zip(_UP, _DOWN, strict=True)):
            links.append(('mask' if z == 3 else f'down{z + 1}', reach_down if z == 3 else f'next{q}', front, reach_up))
            if z:
                links.append((f'up{z - 1}', reach_up, return_, reach_up))
    bp, report = join_components(parts, links)
    inputs = report['inputs']
    report['inputs'] = {'mask': inputs['mask_in_mask'], 'target0': inputs['ground_target']} | {
        name: inputs[port] for z in range(4) for name, port in
        ((f'source{z}', f'down{z}_source'), (f'target{z + 1}', f'check{z}_target'))
    }
    outputs = report['outputs']
    report['outputs'] = {'crystal_ok': outputs['check3_passed']} | {
        f'deleted{z}': outputs[f'check{z}_deleted'] for z in range(4)
    }
    report['corridor_boards'] = [4]  # 底层向上回送板仅分发已算出的标记，不再补全。
    report.update(input_rows='bottom_to_top', mask_bits='bit q selects crystal in quadrant q, integer 0..15',
                  deleted_rows='Cu marks deleted cells, other cells empty, empty rows use null',
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层有线顶盖晶体筛选')
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
