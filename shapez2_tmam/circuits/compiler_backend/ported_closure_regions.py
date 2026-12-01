"""四象限五层闭包的二维扫描带、材料列和半形见证。"""

import argparse
from copy import deepcopy
from functools import cache
from pathlib import Path
from time import perf_counter

from ...mari.blueprint import _kind
from ..circuit import constant
from . import _write_blueprint
from .ported_assembly import _rotate_template, _turn, _wire_corridor
from .ported_closure_logic import (
    _WITNESS_FLAGS, _choose, _ground_support, _material_column_layer, _model, _order_pair,
    _seed_material,
    _seed_restore, _seed_update, _support_encoders, _target_column_reader,
)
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


def _support_templates():
    """中央只传余形，上四层共用一块横向后半形编码板。"""
    _, pack = _support_encoders(5)
    seam = {name: (8 + i, i % 3) for i, name in enumerate(pack.inputs)}
    west = {name: Notch(2, y, z, 'W') for name, (y, z) in seam.items()}
    east = {name: Notch(37, y, z, 'E') for name, (y, z) in seam.items()}
    final = {'north': Notch(28, 2, 0, 'N'), 'south': Notch(28, 17, 0, 'S'),
             'remaining': Notch(37, 10, 0, 'E')}
    upper = _layout(pack, pack.units(), 'Foundation_1x2', 0, 2, ((4, 0), (8, 1), (11, 2)),
                    west, final, front=7, route_budget=350)
    reads = {}
    for level, lanes, stride, align in (
        (5, _LANES[:3], 1, True), (4, _LANES[:3], 2, False),
        (3, ((6, 0), (24, 1), (12, 2)), 2, False), (2, _LANES[:3], 2, False),
    ):
        read, _ = _support_encoders(level)
        reads[level] = _layout(read, read.units(), _BOX, 0, stride, lanes, {'remaining': Notch(2, 10, 0, 'W')},
                               east, front=3 if stride == 1 else 2, align_columns=align, route_budget=1300)
    ground = _ground_support()
    base = _layout(ground, ground.units(), 'Foundation_1x4', 0, 1, ((4, 0), (4, 1), (9, 0), (9, 1), (7, 2)),
                   {'remaining': Notch(-18, 10, 0, 'W')}, {'north': Notch(48, 2, 0, 'N'), 'south': Notch(48, 17, 0, 'S')},
                   front=2, route_budget=450)
    relay = _wire_corridor('Foundation_1x1', {'south': 'row'},
                           {'row': Notch(8, 2, 0, 'N')}, {'south': Notch(8, 17, 0, 'S')})
    return reads, upper, base, relay


_COLUMN_START = {'occupied': (10, 0), 'prefix_pin': (9, 0), 'crystal': (11, 0), 'last_ordinary': (10, 1)}
_COLUMN_BODY = {'occupied': (10, 0), 'prefix_pin': (30, 0), 'crystal': (9, 0), 'last_ordinary': (10, 1),
                'outside_pin': (30, 1), 'gap': (9, 1), 'admissible': (10, 2), 'special': (30, 2)}
_COLUMN_LAST = {'occupied': (10, 0), 'last_ordinary': (10, 1), 'outside_pin': (9, 1), 'gap': (11, 1),
                'admissible': (10, 2), 'special': (9, 2)}
_COLUMN_SEAMS: tuple[dict[str, tuple[int, int]], ...] = (
    {}, _COLUMN_START, _COLUMN_BODY, _COLUMN_BODY, _COLUMN_LAST, {'admissible': (9, 0)},
)


def _rotate_board(bp, report, rotation):
    entry, layout = _rotate_template(bp['BP']['Entries'][0], report, rotation)
    return dict(bp, BP=dict(bp['BP'], Entries=[entry])), layout


def _column_read_board(level, *, from_rows=False):
    model = _target_column_reader(level, from_rows=from_rows)
    inputs = ({'row': Notch(8, 17, 0, 'S')} if from_rows
              else {'remaining': Notch(2, 9 if level == 5 else 10, 0, 'W')})
    outputs = {'mark': Notch(9 if level == 1 else 10, 2, 0, 'N'), 'word': Notch(17, 10, 1, 'E'),
               'height': Notch(17, 9, 0, 'E')}
    if level < 5:
        inputs.update(word=Notch(2, 10, 1, 'W'), height=Notch(2, 9, 0, 'W'))
    if level > 1 and not from_rows:
        outputs['remaining'] = Notch(17, 10, 0, 'E')
    profile = ((5, 1), (8, 0), (9, 2))
    lanes = tuple(profile[i % len(profile)] for i in range(len(model.lane_nets)))
    if from_rows:
        plans = ((candidate, stride, front, aligned) for candidate in (lanes, ((4, 0), (8, 1), (11, 2)))
                 for stride, front, aligned in ((1, 1, True), (2, 2, False), (2, 3, True), (3, 4, False)))
        bp, report = _profile(model, 'Foundation_1x1', 0, inputs, outputs, plans)
    else:
        bp, report = _layout(model, model.units(), 'Foundation_1x1', 0, 1 if level == 5 else 2, lanes,
                             inputs, outputs, front=1, align_columns=level not in (3, 4), route_budget=425)
    return _rotate_board(bp, report, 2)


def _column_check_board(z):
    model = _material_column_layer(z)
    wide = 0 < z < 4
    kind = 'Foundation_1x2' if wide else 'Foundation_1x1'
    inputs = {name: Notch(2, y, layer, 'W') for name, (y, layer) in _COLUMN_SEAMS[z].items()}
    inputs['mark'] = Notch(10 if z == 0 else 9, 2, 0, 'N')
    outputs = {name: Notch(17, y, layer, 'E') for name, (y, layer) in _COLUMN_SEAMS[z + 1].items()}
    lanes = (
        ((3, 0), (11, 0), (3, 1), (11, 1)),
        ((3, 0), (9, 0), (15, 0), (21, 0), (3, 1), (9, 1), (15, 1), (21, 1)),
        ((6, 0), (12, 0), (18, 0), (6, 1), (12, 1), (18, 1), (6, 2), (12, 2)),
        ((2, 0), (8, 0), (14, 0), (20, 0), (26, 0), (32, 0)),
        ((7, 0),),
    )[z]
    frame = 0 if wide else 3
    ins, outs = ({name: _turn(port, frame) for name, port in ports.items()} for ports in (inputs, outputs))
    bp, report = _layout(model, model.units(), kind, (int(wide) + frame) % 4, 2, lanes, ins, outs,
                         front=4 if z == 3 else 2, align_columns=True, route_budget=310)
    return _rotate_board(bp, report, (-frame) % 4)


def target_column(*, from_rows=False):
    """读 q0 的五个原层。材料向西铺开，列判定向东合拢。"""
    start = perf_counter()
    modules, links = {}, []
    for z in range(5):
        read, check = f'm{z}', f'a{z}'
        modules[read] = _component(*_column_read_board(z + 1, from_rows=from_rows), (z, 0))
        modules[check] = _component(*_column_check_board(z), (z, 1))
        links.append((read, 'mark', check, 'mark'))
        if z:
            fields = ('word', 'height') if from_rows else ('remaining', 'word', 'height')
            links.extend((read, field, f'm{z-1}', field) for field in fields)
            links.extend((f'a{z-1}', name, check, name) for name in _COLUMN_SEAMS[z])
    bp, report = _finish(modules, links, start, templates=len(modules))
    inputs = report['inputs']
    report['inputs'] = {f'row{z}': inputs[f'm{z}_row'] for z in range(5)} if from_rows else {'target': inputs['m4_remaining']}
    report['outputs'] = {name: report['outputs'][port] for name, port in
                         (('word', 'm0_word'), ('height', 'm0_height'), ('admissible', 'a4_admissible'))}
    return bp, report


def dual_scan(*, from_target=False):
    """南北各扫描同一组支撑码；可从中央拆层编码，或直接提供五个支撑码。"""
    start = perf_counter()
    fronts, back = _scan_templates()
    templates = _support_templates() if from_target else None
    row_tap = None if from_target else _wire_corridor(
        'Foundation_1x1', {'north': 'row', 'south': 'row'}, {'row': Notch(2, 10, 0, 'W')},
        {'north': Notch(8, 2, 0, 'N'), 'south': Notch(8, 17, 0, 'S')},
    )
    scan_x, south_y = (2, 4) if from_target else (0, 3)
    modules, links = {}, []
    for i, level in enumerate(LEVELS):
        x = 4 * i
        row = f'row{level}'
        south = row
        if templates is not None:
            readers, upper, base, relay = templates
            if level == 1:
                reader = row
                modules[row] = _component(base[0], base[1], (x + 1, 2))
            else:
                reader = f'read{level}'
                read = readers[level]
                modules[reader] = _component(read[0], read[1], (x, 2))
                modules[row] = _component(upper[0], upper[1], (x + 2, 2))
                links.extend((reader, name, row, name) for name in read[1]['outputs'])
            if i:
                links.append((f'row{level+1}', 'remaining', reader, 'remaining'))
            south = f'south{level}'
            modules[south] = _component(relay[0], relay[1], (x + 3, 3))
            links.append((row, 'south', south, 'row'))
        else:
            assert row_tap is not None
            modules[row] = _component(row_tap[0], row_tap[1], (x + 1, 2))
        for cut, y in ((0, 0), (1, south_y)):
            before, after = f'cut{cut}_front{level}', f'cut{cut}_back{level}'
            for name, (bp, report), shift in ((before, fronts[cut], 0), (after, back, 2)):
                modules[name] = _component(_height_template(bp, 5, level), report, (x + shift + scan_x, y))
            links.extend((before, name, after, name) for name in _scan_ports())
            links.append((south if cut else row, 'south' if cut else 'north', before, 'row'))
            if i:
                links.extend((f'cut{cut}_back{level+1}', name, before, name) for name in HEIGHTS)
    bp, report = _finish(modules, links, start, templates=10 if from_target else 4)
    report['corridor_boards'] = [i for i, name in enumerate(modules)
                                 if name.startswith('south' if from_target else 'row')]
    return bp, report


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


def _seed_boards(ground, *, guard=False):
    kind = ('Foundation_1x2', 0)
    seam = dict(zip(_WITNESS_FLAGS, ((29, 0), (29, 1), (29, 2), (9, 0), (9, 1)), strict=True))
    memory = ('left', 'right') if ground else _MEMORY
    work = _model(_WORDS, lambda c, p: {k: v for k, v in _seed_material(c, p, ground).items()
                                       if not ground or k not in _WORDS})

    def update(c, p):
        fields = _seed_update(c, p, 1 if ground else 5)
        if ground:
            restored = _seed_restore(c, p | fields)
            if guard:
                restored['left'] = _choose(c, p['permit'], p['permit'], restored['left'])
            return restored
        return fields | {'ceiling': p['ceiling'], 'swap': p['swap']}

    advance = _model((*_MEMORY, *_WITNESS_FLAGS, *(('permit',) if guard else ())), update)
    material = _build_netlist(work, platform=kind, input_ports=_seed_ports(_WORDS, 2, 'W'),
                              output_ports={**({} if ground else _seed_ports(_WORDS, 37, 'E')),
                                            **{key: Notch(x, 17, z, 'S') for key, (x, z) in seam.items()}})
    state = _build_netlist(advance, platform=kind,
                           input_ports={**_seed_ports(_MEMORY, 2, 'W'),
                                        **{key: Notch(x, 2, z, 'N') for key, (x, z) in seam.items()},
                                        **({'permit': Notch(37, 10, 2, 'E')} if guard else {})},
                           output_ports=_seed_ports(memory, 37, 'E'))
    return material, state


@cache
def _seed_templates():
    order = _order_pair()
    destinations = {**_seed_ports(_WORDS, 17, 'E'),
                    **{name: Notch(p.x, p.y+20, p.level, p.side)
                       for name, p in _seed_ports(_MEMORY, 17, 'E').items()}}
    order_board = _build_netlist(order, platform=('Foundation_1x2', 1),
                                 input_ports=_seed_ports(order.inputs, 2, 'W'), output_ports=destinations)
    return order_board, _seed_boards(False), _seed_boards(True)


def seed_pair(*, guard=False):
    """两列材料与当前见证同步向东推进，读完后恢复原列序。"""
    start = perf_counter()
    order, regular, floor = _seed_templates()
    if guard:
        floor = _seed_boards(True, guard=True)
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
