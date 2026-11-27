"""四象限五层闭包的二维扫描带与半形见证模板。"""

import argparse
from copy import deepcopy
from pathlib import Path
from time import perf_counter

from ...mari.blueprint import _kind
from ..circuit import constant
from . import _write_blueprint
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _WITNESS_FLAGS, _model, _order_pair, _seed_material, _seed_restore, _seed_update
from .ported_join import join_components
from .ported_layout import Notch, _build_netlist, _layout
from .ported_prefix_scan import _back, _front, _SIGNALS
from .ported_replay import BatchReplay
from .ported_support_scan import HEIGHTS, LEVELS

_BOX = 'Foundation_2x2'
_LANES = ((4, 0), (9, 1), (21, 0), (28, 2))
_ROW_NOTCHES = (8, 9, 10, 11)


def _component(bp: dict, layout: dict, position: tuple[int, int]) -> tuple[dict, dict, tuple[int, int]]:
    ports = {side: {name: (0, pad) for name, pad in layout[side].items()} for side in ('inputs', 'outputs')}
    return bp, ports, position


def _profile(model, kind, rotation, ins, outs, plans):
    last_error = None
    for lanes, stride, front, aligned in plans:
        try:
            return _layout(model, model.units(), kind, rotation, stride, lanes, ins, outs,
                           front=front, align_columns=aligned, route_budget=1300)
        except ValueError as error:
            last_error = error
    raise ValueError(f'{kind}/{rotation} 的模板未布通：{last_error}') from last_error


def _height_template(bp, old, new):
    """扫描同一角色的网表只改变比较阈值与本轮高度常量。"""
    if new == old:
        return bp
    clone = deepcopy(bp)
    for entry in clone['BP']['Entries'][0]['B']['Entries']:
        if _kind(entry) == 'ConstantSignal' and entry.get('C') == constant(old):
            entry['C'] = constant(new)
    return clone


def _scan_ports():
    return {f'{name}{q}': (8 + 20 * (q // 2) + q % 2 + 2 * (i // 3), i % 3)
            for q in range(4) for i, name in enumerate(_SIGNALS)}


def _scan_templates():
    seam = _scan_ports()
    state = {name: Notch(2, *seam[name], 'W') for name in HEIGHTS}
    front_out = {name: Notch(37, *site, 'E') for name, site in seam.items()}
    back_in = {name: Notch(2, *site, 'W') for name, site in seam.items()}
    back_out = {name: Notch(37, *seam[name], 'E') for name in HEIGHTS}
    front_lanes = tuple((y + i // 3, (z + i % 3) % 3) for y, z in _LANES for i in range(len(_SIGNALS)))
    back = _profile(_back(5), _BOX, 0, back_in, back_out, ((_LANES, 3, 7, True),))
    fronts = []
    for cut in (0, 1):
        south = cut == 0
        row = Notch(28, 37 if south else 2, 0, 'S' if south else 'N')
        model = _front(5, alternate=bool(cut))
        plans = ((front_lanes, stride, front, True) for stride, front in ((3, 5), (3, 7), (2, 4), (3, 3), (4, 4)))
        fronts.append(_profile(model, _BOX, 0, {**state, 'row': row}, front_out, plans))
    return fronts, back


def dual_scan():
    """中央向南北分送本层编码；每种切向只把自己的四个高度传给下一层。"""
    start = perf_counter()
    fronts, back = _scan_templates()
    row_tap = _wire_corridor('Foundation_1x1', {'north': 'row', 'south': 'row'},
                             {'row': Notch(2, 10, 0, 'W')},
                             {'north': Notch(8, 2, 0, 'N'), 'south': Notch(8, 17, 0, 'S')})
    modules, links = {}, []
    for i, level in enumerate(LEVELS):
        x = 4 * i
        row = f'row{level}'
        modules[row] = _component(*row_tap, (x + 1, 2))
        for cut, y in ((0, 0), (1, 3)):
            before, after = f'cut{cut}_front{level}', f'cut{cut}_back{level}'
            for name, (bp, report), shift in ((before, fronts[cut], 0), (after, back, 2)):
                modules[name] = _component(_height_template(bp, 5, level), report, (x + shift, y))
            links.extend((before, name, after, name) for name in _scan_ports())
            links.append((row, 'south' if cut else 'north', before, 'row'))
            if i:
                links.extend((f'cut{cut}_back{level+1}', name, before, name) for name in HEIGHTS)
    return _finish(modules, links, start, templates=4)


def _finish(modules, links, start, *, templates):
    bp, report = join_components(modules, links)
    report.update(layout_seconds=round(perf_counter() - start, 4), templates=templates,
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def _seed_ports(fields, x, side):
    return {name: Notch(x, _ROW_NOTCHES[i // 3], i % 3, side)
            for i, name in enumerate(fields)}


_WORDS = ('low', 'high')
_MEMORY = ('required', 'ceiling', 'candidate', 'supported', 'swap')


def _seed_boards(ground):
    kind = ('Foundation_1x2', 0)
    seam = dict(zip(_WITNESS_FLAGS, ((29, 0), (29, 1), (29, 2), (9, 0), (9, 1)), strict=True))
    memory = ('left', 'right') if ground else _MEMORY
    work = _model(_WORDS, lambda c, p: {k: v for k, v in _seed_material(c, p, ground).items()
                                       if not ground or k not in _WORDS})

    def update(c, p):
        fields = _seed_update(c, p, 1 if ground else 5)
        if ground:
            return _seed_restore(c, p | fields)
        return fields | {'ceiling': p['ceiling'], 'swap': p['swap']}

    advance = _model((*_MEMORY, *_WITNESS_FLAGS), update)
    material = _build_netlist(work, platform=kind, input_ports=_seed_ports(_WORDS, 2, 'W'),
                              output_ports={**({} if ground else _seed_ports(_WORDS, 37, 'E')),
                                            **{key: Notch(x, 17, z, 'S') for key, (x, z) in seam.items()}})
    state = _build_netlist(advance, platform=kind,
                           input_ports={**_seed_ports(_MEMORY, 2, 'W'),
                                        **{key: Notch(x, 2, z, 'N') for key, (x, z) in seam.items()}},
                           output_ports=_seed_ports(memory, 37, 'E'))
    return material, state


def _seed_templates():
    order = _order_pair()
    destinations = {**_seed_ports(_WORDS, 17, 'E'),
                    **{name: Notch(p.x, p.y+20, p.level, p.side)
                       for name, p in _seed_ports(_MEMORY, 17, 'E').items()}}
    order_board = _build_netlist(order, platform=('Foundation_1x2', 1),
                                 input_ports=_seed_ports(order.inputs, 2, 'W'), output_ports=destinations)
    return order_board, _seed_boards(False), _seed_boards(True)


def seed_pair():
    """两列材料与当前见证同步向东推进，读完后恢复原列序。"""
    start = perf_counter()
    order, regular, floor = _seed_templates()
    modules = {'order': _component(order[0], order[1], (0, 0))}
    links = []
    for i, level in enumerate(LEVELS):
        material, state = (floor if level == 1 else regular)
        x = 1 + 2 * i
        tag, update = f'material{level}', f'update{level}'
        modules[tag] = _component(material[0], material[1], (x, 0))
        modules[update] = _component(_height_template(state[0], 5, level) if level > 1 else state[0], state[1], (x, 1))
        links.extend((tag, key, update, key) for key in _WITNESS_FLAGS)
        links.extend(('order' if i == 0 else f'material{level+1}', key, tag, key) for key in _WORDS)
        links.extend(('order' if i == 0 else f'update{level+1}', key, update, key) for key in _MEMORY)
    return _finish(modules, links, start, templates=5)


def main():
    parser = argparse.ArgumentParser(description='生成二维双切向扫描与半形见证的独立原生样件')
    parser.add_argument('--output-dir', type=Path, required=True)
    output = parser.parse_args().output_dir
    try:
        _write_blueprint(*dual_scan(), output / 'scan.spz2bp')
        _write_blueprint(*seed_pair(), output / 'seed.spz2bp')
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
