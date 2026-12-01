"""按顶盖请求合装 Pin 图像检查和递归准入。"""

import argparse
from pathlib import Path

from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from ._leaf_floor import LeafFloor
from ._leaf_layout import _wire
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _eq, _model
from .ported_floor_overlay import wire_in_place
from .ported_floor_wires import orient
from .ported_kg_support import _board
from .ported_layout import Notch
from .ported_pin_cap_plan import _omit_ports
from .ported_pin_crystals import build as build_crystals
from .ported_pin_descent import build as build_descent
from .ported_pin_enum import _place
from .ported_pin_landings import build as build_landings
from .ported_pin_stationary import build as build_stationary
from .ported_support_hub import _REACHED, _report, build as build_hub

_ROWS = range(5)
_LOWER = range(4)


def _verdict():
    def decide(c, p):
        n = CornerProgram(c)
        image, descent = (_eq(c, p['filter_request'], Literal(value)) for value in (1, 2))
        img_ready = n.and_(image, p['pin_img_ready'])
        desc_ready = n.and_(descent, p['pin_desc_ready'])
        image_ok = n.and_(img_ready, p['crystal_ok'], p['landing_ok'], p['stationary_ok'])
        descent_ok = n.and_(desc_ready, p['local_ok'], p['pin_desc_ok'])
        return {'pin_img_req': image, 'pin_desc_req': descent, 'filter_ready': n.or_(img_ready, desc_ready),
                'filter_ok': n.or_(image_ok, descent_ok)}

    model = _model(('filter_request', 'crystal_ok', 'landing_ok', 'stationary_ok', 'local_ok',
                    'pin_img_ready', 'pin_desc_ready', 'pin_desc_ok'), decide)
    ins: dict[str, tuple[int, int] | Notch] = {
        name: (8 + i, 0) for i, name in enumerate(('crystal_ok', 'landing_ok', 'stationary_ok', 'local_ok'))
    }
    ins.update({name: Notch(28 + i, 2, 0, 'N') for i, name in enumerate(
        ('filter_request', 'pin_img_ready', 'pin_desc_ready', 'pin_desc_ok'))})
    outs = {name: (8 + i, 0) for i, name in enumerate(model.outputs)}
    return _place(model, width=2, inputs=ins, outputs=outs, front=5)


def _parts():
    return {'crystal': build_crystals(), 'landing': build_landings(), 'stationary': build_stationary(),
            'descent': build_descent(), 'verdict': _verdict()}


def _side_lines(names):
    def pins(x, side):
        return {name: Notch(x, 8 + i % 4, i // 4, side) for i, name in enumerate(names)}

    bp, report = _board(*_wire_corridor('Foundation_1x1', {name: name for name in names}, pins(2, 'W'), pins(17, 'E')))
    return bp, dict(report, corridor_boards=[0])


def _signals(parts):
    nets = {}
    for z in _LOWER:
        src = f'source{z}'
        feed = (None, src)
        nets[feed] = [(name, src) for name in ('crystal', 'landing', 'stationary', 'descent')]
        nets[feed].append(('send', f'desc_row{z}'))
        for module, field in (('crystal', 'deleted'), ('landing', 'stationary')):
            name = f'{field}{z}'
            nets[module, name] = [('stationary', name)]
    for z in _ROWS:
        row = f'target{z}'
        nets[None, row] = [(name, row) for name in ('crystal', 'landing', 'stationary') if row in parts[name][1]['inputs']]
        nets[None, row].append(('descent', f'pushed{z}'))
    nets[None, 'mask'] = [('crystal', 'mask'), ('descent', 'mask')]
    for part, field in (('crystal', 'crystal_ok'), ('landing', 'landing_ok'),
                        ('stationary', 'stationary_ok'), ('descent', 'local_ok')):
        nets[part, field] = [('verdict', field)]
        parts[part][1]['observe'][field] = parts[part][1]['outputs'][field]
    nets['descent', 'template4'] = [('send', 'desc_row4')]
    for z in _ROWS:
        name = f'live{z}'
        nets['stationary', name] = [('live', name)]
    for name in ('pin_img_req', 'pin_desc_req'):
        nets['verdict', name] = [('send', name)]
    return nets


_PLACEMENT = {
    'crystal': (2, 13, 1), 'landing': (0, 0, 5), 'stationary': (2, 14, 9),
    'descent': (2, 0, 0), 'verdict': (0, 13, 8),
}


def _assemble(pieces, placement, bounds, *, blank_cost=4, source_rows=None):
    parts = {}
    for name, pair in pieces.items():
        turn, x, y = placement[name]
        parts[name] = (*orient(pair, turn), (x, y))
    parts['send'] = (*_side_lines(tuple(f'desc_row{z}' for z in _ROWS) + ('pin_img_req', 'pin_desc_req')), (21, 7))
    parts['live'] = (*_side_lines(tuple(f'live{z}' for z in _ROWS)), (21, 12))
    source, interface, _ = parts['stationary']
    _omit_ports(source, interface['inputs'], ('target0',))
    nets = _signals(parts)
    published = {}
    if source_rows is not None:
        parts['origin'] = (*orient(source_rows), (-7, 1))
        for z in _LOWER:
            row = f'source{z}'
            nets['origin', row] = nets.pop((None, row))
            published['origin', row] = row
        for name in ('mask', *(f'target{z}' for z in _ROWS)):
            nets[None, name].append(('origin', name))
    first = (*[('stationary', f'live{z}') for z in _ROWS], *[('landing', f'stationary{z}') for z in _LOWER],
             (None, 'mask'), ('descent', 'template4'),
             ('stationary', 'stationary_ok'), ('landing', 'landing_ok'))
    if source_rows is None:
        bp, report = wire_in_place(parts, nets, published, bounds, blank_cost=blank_cost, route_attempts=96,
                                   route_first=first)
    else:
        priority = (*(('origin', f'source{z}') for z in _LOWER), *first)
        bp, report = _wire(parts, nets, published, bounds, LeafFloor, blank_cost=blank_cost,
                           route_attempts=64, retries=10, priority=priority)
    for z, name in enumerate(_REACHED):
        report['inputs'][name] = report['inputs'].pop(f'reached{z}')
    report.update(component='pin-filter-wired', request_modes={'1': 'pin_img', '2': 'pin_desc'},
                  rows='bottom_to_top', ready_requires_settled_inputs=True)
    return _report(bp, report)


def build():
    """生成同一原色输入驱动的图像检查和递归准入电路。"""
    return _assemble(_parts(), _PLACEMENT, (-1, -1, 22, 14))


def build_with_source(source_rows):
    """由同一来源件直接扇出四行，省去独立筛选件的中间凹口。"""
    return _assemble(_parts(), _PLACEMENT, (-10, -4, 25, 18), blank_cost=2, source_rows=source_rows)


def hub_connections():
    nets = {('filter', f'{name}_req'): [('hub', f'{name}_req')] for name in ('pin_img', 'pin_desc')}
    for z in _ROWS:
        nets['filter', f'live{z}'] = [('hub', f'pin_img_row{z}')]
        nets['filter', f'desc_row{z}'] = [('hub', f'pin_desc_row{z}')]
        nets['hub', f'reached_row{z}'] = [('filter', f'reached_row{z}')]
    for name in ('pin_img_ready', 'pin_desc_ready', 'pin_desc_ok'):
        nets['hub', name] = [('filter', name)]
    # 回报先穿过比较板边缘，再安排成组数据及其公用通道。
    priority = ('pin_desc_ok', 'pin_desc_ready', 'pin_img_ready', 'pin_desc_req', 'pin_img_req', 'reached',
                'desc_row4', 'desc_row3', 'desc_row', 'live')

    def rank(wire):
        name = wire[0][1]
        return next((i for i, prefix in enumerate(priority) if name.startswith(prefix)), len(priority))

    return dict(sorted(nets.items(), key=rank))


def link(hub, filters, *, source_offset=0):
    """将两类 Pin 请求、扫描输入和返回短距端口实接到共享枢纽。"""
    parts = {'filter': (*orient(filters), (0, 0)), 'hub': (*orient(hub, 1), (25 + source_offset, 6))}
    nets = hub_connections()
    for (module, name) in nets:
        parts[module][1]['observe'][name] = parts[module][1]['outputs'][name]
    first = tuple((None, f's_row{z}') for z in _ROWS)
    cuts = tuple(f'hub_{name}' for name in hub[1].get('feedback_cuts', ()))
    right = 50 if cuts else 44
    bp, report = wire_in_place(parts, nets, {}, (-3, -3, right + source_offset, 32), blank_cost=0.5,
                               route_attempts=96, route_first=first)
    report['component'] = 'pin-filter-hub-linked'
    if cuts:
        report['feedback_cuts'] = cuts
        return bp, report
    pin_inputs = tuple(name for name in report['inputs'] if name.startswith(('source', 'target', 'mask', 'filter_')))
    pin_outputs = ('filter_ready', 'filter_ok')
    routes = {
        'preflight': (('preflight_req', *(f'preflight_row{z}' for z in _ROWS)), ('preflight_ready', 'preflight_ok')),
        's': (('s_req', 's_grounded', *(f's_row{z}' for z in _ROWS)), ('s_ready', 's_ok')),
        'pin_img': (pin_inputs, (*pin_outputs, 'filter_stationary_stationary_ok', 'hub_pin_img_ready',
                                 *(f'hub_{name}' for name in _REACHED))),
        'pin_desc': (pin_inputs, (*pin_outputs, 'hub_pin_desc_ready', 'hub_pin_desc_ok', 'filter_descent_local_ok')),
        'arbitration': (('preflight_req', 's_req', 'filter_request'), ('support_fault',)),
    }
    return _report(bp, report, routes)


def main():
    parser = argparse.ArgumentParser(description='生成原生有线 Pin 图像与递归准入筛选器')
    parser.add_argument('--linked', action='store_true', help='同时接入四路共享支撑扫描枢纽')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        filters = build()
        _write_blueprint(*(link(build_hub(), filters) if args.linked else filters), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
