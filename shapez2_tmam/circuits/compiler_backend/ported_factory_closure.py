"""从固定原层五行求双切向闭包和选中切向的前缀高度。"""

import argparse
from pathlib import Path

from ...synthesis.physics import Rules
from ..circuit import Literal, Ref
from ..corner_program import CornerProgram
from . import _write_blueprint
from . import ported_leaf_packets as packet
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _pack, _wire
from ._parallel import compute_scope, ordered_map
from .ported_closure_logic import _EMPTY_HEIGHT, _choose, _eq, _gate, _lt, _model, _rotate, _support_encoders, _support_half
from .ported_closure_regions import _profile, dual_scan, seed_pair
from .ported_factory_rows import _ROW, _add, _parts
from .ported_floor_overlay import _site, trim_unused_wires
from .ported_floor_wires import _end, orient
from .ported_leaf_recipe import _build_part
from .ported_pin_enum import _ZERO
from .ported_replay import BatchReplay
from .ported_support_scan import HEIGHTS
from .ported_target_closure import _board, _cut_select
from .ported_layout import Notch, _layout


_RULES = Rules()
_EMPTY_WORD = Literal(_RULES.parse(':'.join(('Cu------',) * 5)))
_LOOSE, _ANCHOR, _PACKED_CRYSTAL = (Literal(_RULES.parse(cell)) for cell in ('Cu------', 'Ru------', 'P-------'))
_INPUTS = (*_ROW, 'optional_top')
_OUTPUTS = ('chosen', 'exhausted', 'alternate', *HEIGHTS)


def _guard(c, p):
    n = CornerProgram(c)
    absent = n.and_(*(_eq(c, p[f'word{q}'], _EMPTY_WORD) for q in range(4)))
    admissible = n.and_(*(p[f'admissible{q}'] for q in range(4)))
    crystal = n.or_(*(_lt(c, _ZERO, p[f'h{q}']) for q in range(4)))
    # 无晶形状采用普通 K 支撑判定，可选顶盖只影响含晶扫描。
    return {'permit': _choose(c, absent, Literal(_EMPTY_HEIGHT), _choose(c, admissible, _ZERO, Literal(-1))),
            'skip_append': n.and_(crystal, p['optional_top'])}


def _pack_front(c, p):
    return {'front': _support_half(c, p['row'], p.get('below'), (0, 1))}


def _pack_back(c, p):
    back = _support_half(c, p['row'], p.get('below'), (2, 3))
    return {'packed': c.add('VirtualStacker', p['front'], back)}


def _roof_codes(c, p):
    packed = p['packed']
    return {'scan_row': _gate(c, 'If', packed, _gate(c, 'Not', p['skip_append'])),
            **{f'code{q}': c.add('VirtualAnalyzer', _rotate(c, packed, q)) for q in range(4)}}


def _roof_height(c, p):
    n = CornerProgram(c)
    own, peer, height = p['own'], p['peer'], p['height']
    top = Literal(5)
    def at_least(value, minimum):
        return c.add('LogicGateCompare', value, minimum, config='Ag==')

    keep_top = at_least(height, top)
    peer_kept = at_least(p['peer_height'], top)
    anchor = n.and_(p['skip_append'], _eq(c, own, _ANCHOR), _eq(c, peer, _LOOSE), peer_kept,
                    at_least(height, _ZERO))
    missing = n.and_(p['skip_append'], keep_top, _eq(c, own, _LOOSE),
                     n.not_(n.or_(_eq(c, peer, _ANCHOR), _eq(c, peer, _PACKED_CRYSTAL))))
    values = ((top, anchor), (Literal(-1), missing), (height, n.not_(n.or_(anchor, missing))))
    branches = tuple(_gate(c, 'If', value, flag) for value, flag in values)
    c.aliases.append(branches)
    return {'height_out': branches[0]}


def _models():
    guards = tuple(f'{name}{q}' for name in ('word', 'admissible', 'h') for q in range(4))
    yield 'guard', packet.part((*guards, 'optional_top'), _guard)
    yield 'roof_codes', packet.part(('packed', 'skip_append'), _roof_codes)
    yield 'roof_height', packet.part(('own', 'peer', 'height', 'peer_height', 'skip_append'), _roof_height)


def _upper_back():
    _, model = _support_encoders(5)
    ins = {name: Notch(2, 8 + i, i % 3, 'W') for i, name in enumerate(model.inputs)}
    outs = {'north': Notch(28, 2, 0, 'N'), 'south': Notch(28, 17, 0, 'S'),
            'remaining': Notch(37, 10, 0, 'E')}
    bp, layout = _layout(model, model.units(), 'Foundation_1x2', 0, 2, ((4, 0), (8, 1), (11, 2)),
                         ins, outs, front=7, route_budget=350)
    discarded = (layout['inputs'].pop('remaining'), layout['outputs'].pop('remaining'), layout['outputs'].pop('south'))
    sites = {_site(pin) for pin in discarded}
    entries = bp['BP']['Entries'][0]['B']['Entries']
    entries[:] = [entry for entry in entries if _site(entry) not in sites]
    layout['outputs']['packed'] = layout['outputs'].pop('north')
    return {'port': orient(_board(bp, layout))}


def _encoder(front, ground):
    if not front and not ground:
        return _upper_back()
    fields = ('row',) if ground else ('row', 'below')
    back_fields = ('row', 'front') if ground else ('row', 'front', 'below')
    model = _model(fields if front else back_fields, _pack_front if front else _pack_back)
    root = next(iter(model.outputs.values()))
    if not front:
        half = model.gates[next(iter(model.writers[root]))].inputs[1]
        assert isinstance(half, Ref)
        root = model.nets[half]
    stack = model.gates[next(iter(model.writers[root]))]
    left, right = stack.inputs
    assert isinstance(left, Ref) and isinstance(right, Ref)
    model.lane_nets = model.nets[left], model.nets[right], next(iter(model.outputs.values()))
    error = None
    for width, kind in ((1, 'Foundation_1x1'), (2, 'Foundation_1x2')):
        for across in (False, True):
            ins = {name: Notch(2, 8 + i, i % 3, 'W') for i, name in enumerate(model.inputs)}
            if across and not ground:
                ins['below'] = Notch(8, 2, 0, 'N')
            name = next(iter(model.outputs))
            for pad in (Notch(20 * width - 3, 10, 0, 'E'), Notch(20 * width - 12, 2, 0, 'N')):
                plans = ((lanes, stride, offset, aligned) for lanes in (((4, 0), (8, 1), (11, 2)),
                                                                       ((5, 1), (10, 0), (9, 2)))
                         for stride, offset, aligned in ((2, 4, True), (1, 2, False), (2, 3, False),
                                                         (2, 7, True), (2, 7, False)))
                try:
                    return {'port': orient(_board(*_profile(model, kind, 0, ins, {name: pad}, plans)))}
                except ValueError as caught:
                    error = caught
    raise ValueError(f'原色行支撑编码未布通 front={front}, ground={ground}') from error


def _components():
    parts = _parts(with_bounds=False)
    tasks = tuple(_models())
    templates = dict(zip((name for name, _ in tasks), ordered_map(_build_part, tasks), strict=True))
    templates = {name: {key: orient(value[0]) for key, value in group.items()} for name, group in templates.items()}
    guard = ('optional_top', 'permit', 'skip_append',
             *(f'{name}{q}' for name in ('word', 'admissible', 'h') for q in range(4)))
    _add(parts, templates['guard'], 'guard', {field: field for field in guard})
    encoders = {(front, ground): _encoder(front, ground) for front in (True, False) for ground in (True, False)}
    for z in range(5):
        fields = {'row': f'row{z}', 'below': f'row{z-1}', 'front': f'front{z}', 'packed': f'packed{z}'}
        for half in ('front', 'back'):
            _add(parts, encoders[half == 'front', z == 0], f'{half}{z}', fields)

    seeds = [orient(seed_pair(guard=half == 0)) for half in range(2)]
    scan_ports = {f'row{z + 1}_row': f'packed{z}' for z in range(5)}
    scan_ports['row5_row'] = 'scan_row'
    roof_codes = {name: name for name in ('skip_append', 'scan_row', *(f'code{q}' for q in range(4)))}
    _add(parts, templates['roof_codes'], 'roof_codes', roof_codes | {'packed': 'packed4'})
    for cut in range(2):
        for q, h in enumerate(HEIGHTS):
            peer = q ^ 1
            fields = {'own': f'code{(cut + q) % 4}', 'peer': f'code{(cut + peer) % 4}',
                      'height': f'seed{cut}_{q}', 'peer_height': f'seed{cut}_{peer}',
                      'skip_append': 'skip_append', 'height_out': f'roof{cut}_{q}'}
            _add(parts, templates['roof_height'], f'roof{cut}_{q}', fields)
            scan_ports[f'cut{cut}_front5_{h}'] = f'roof{cut}_{q}'
            scan_ports[f'cut{cut}_back1_{h}'] = f'c{cut}{h}'
        for half in range(2):
            fields = {'update1_permit': 'permit'}
            for side, label in enumerate(('left', 'right')):
                index = 2 * half + side
                q = (cut + index) % 4
                fields.update({f'order_{label}': f'word{q}', f'order_{label}_h': f'h{q}',
                               f'update1_{label}': f'seed{cut}_{index}'})
            _add(parts, {'seed': seeds[half]}, f'seed{cut}_{half}', fields)
    _add(parts, {'scan': orient(dual_scan())}, 'scan', scan_ports)
    select = (*_OUTPUTS, *(f'c{cut}{h}' for cut in range(2) for h in HEIGHTS))
    # 输出高度名与逐列晶高区分，组装完成后再恢复公开名称。
    fields = {field: field for field in select}
    fields.update({h: f'out_{h}' for h in HEIGHTS})
    _add(parts, {'select': orient(_cut_select())}, 'select', fields)
    return parts


@compute_scope()
def build():
    parts = _components()
    sources, nets = _graph(parts, _INPUTS)
    published = {sources[f'out_{field}' if field in HEIGHTS else field]: field for field in _OUTPUTS
                 if sources[f'out_{field}' if field in HEIGHTS else field] in nets}
    placed, bounds = _pack(parts, {source: sinks for source, sinks in nets.items() if source[0] is not None}, 53, spacing=2)
    # 顶层开关直接朝外，五行总线可分配其余走廊。
    guard = parts['guard']
    _, facing, _, _ = _end((*guard, (0, 0)), 'inputs', 'optional_top')
    placed['guard'] = *orient(guard, (2 - facing) % 4), (-2, placed['guard'][2][1])
    routed = {source: sinks for source, sinks in nets.items() if source[0] is not None or len(sinks) > 1}
    bp, report = trim_unused_wires(*_wire(placed, routed, published, bounds, LeafFloor,
                                          blank_cost=2, route_attempts=56, retries=15))
    report['outputs'] = {name.removeprefix('out_'): port for name, port in report['outputs'].items()}
    if set(report['inputs']) != set(_INPUTS) or set(report['outputs']) != set(_OUTPUTS):
        raise ValueError(f"原色行闭包端口与接口表不一致：{list(report['inputs'])} → {list(report['outputs'])}")
    replay = BatchReplay(bp, report)
    if replay.feedback_components:
        raise ValueError('原色行闭包成图存在反馈环')
    report.update(component='factory-row-closure-wired', dependency_nodes=replay.combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出固定五行、可选顶盖的双切向闭包')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
