"""四个尾部支撑调用方共享一份有线 K/G 扫描。"""

import argparse
from pathlib import Path

from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_closure_logic import _eq, _gate, _model
from .ported_floor_overlay import wire_in_place
from .ported_floor_wires import orient
from .ported_kg_support import build as build_support
from .ported_layout import Notch
from .ported_pin_enum import _place
from .ported_replay import BatchReplay

_ROUTES = ('preflight', 's', 'pin_img', 'pin_desc')
_FLAGS = {name: (8 + i, 0) for i, name in enumerate(_ROUTES)}
_ROWS = tuple(f'row{z}' for z in range(5))
_REACHED = tuple(f'reached_{name}' for name in _ROWS)
_ONE = Literal(1)


def _arbitration():
    def select(c, p):
        n = CornerProgram(c)
        a, b, d, e = (_eq(c, p[f'{name}_req'], _ONE) for name in _ROUTES)
        overlap = n.or_(n.and_(a, b), n.and_(d, e), n.and_(n.or_(a, b), n.or_(d, e)))
        active = {name: n.and_(req, n.not_(overlap)) for name, req in zip(_ROUTES, (a, b, d, e), strict=True)}
        grounded = n.or_(n.not_(active['s']), _eq(c, p['s_grounded'], _ONE))
        owners = tuple(_gate(c, 'If', Literal(i), active[name]) for i, name in enumerate(_ROUTES, 1))
        c.aliases.append(owners)
        return active | {'owner': owners[0], 'grounded': grounded,
                         'optional_top': active['pin_desc'], 'support_fault': overlap}

    model = _model(tuple(f'{name}_req' for name in _ROUTES) + ('s_grounded',), select)
    ins = {name: (8 + i % 4, i // 4) for i, name in enumerate(model.inputs)}
    outs = _FLAGS | {'owner': Notch(8, 2, 1, 'N'),
        'grounded': Notch(28, 2, 0, 'N'), 'optional_top': Notch(29, 2, 0, 'N'),
        'support_fault': Notch(11, 17, 1, 'S')}
    return _place(model, width=2, inputs=ins, outputs=outs, front=5, separate=False)


def _select_row(last):
    names = tuple(f'{name}_data' for name in _ROUTES)

    def choose(c, p):
        branches = tuple(_gate(c, 'If', p[src], p[name]) for src, name in zip(names, _ROUTES, strict=True))
        c.aliases.append(branches)
        return {'row': branches[0]} | ({} if last else {name: p[name] for name in _ROUTES})

    model = _model((*names, *_ROUTES), choose)
    ins = _FLAGS | {name: Notch(8 + i, 17, 0, 'S') for i, name in enumerate(names)}
    ins.update({name: Notch(8 + i, 17, i + 1, 'S') for i, name in enumerate(names[:2])})
    outs = ({} if last else _FLAGS) | {'row': Notch(8, 2, 0, 'N')}
    return _place(model, inputs=ins, outputs=outs, separate=False)


def _acceptance():
    checked = ('preflight', 's', 'pin_desc')

    def gate(c, p):
        active = {name: _eq(c, p['owner'], Literal(_ROUTES.index(name) + 1)) for name in checked}
        return {f'{name}_ok': _gate(c, 'And', ready, p['accepted']) for name, ready in active.items()} | {
            f'{name}_ready': ready for name, ready in active.items()}

    model = _model(('owner', 'accepted'), gate)
    ins = {'owner': Notch(9, 17, 0, 'S'), 'accepted': Notch(8, 17, 0, 'S')}
    outs = {name: Notch(8 + i % 4, 2, i // 4, 'N') for i, name in enumerate(model.outputs)}
    return _place(model, inputs=ins, outputs=outs, separate=False)


def _reached():
    def gate(c, p):
        active = _eq(c, p['owner'], Literal(_ROUTES.index('pin_img') + 1))
        return {name: _gate(c, 'If', p[name], active) for name in _REACHED} | {'pin_img_ready': active}

    model = _model((*_REACHED, 'owner'), gate)
    slots = dict(zip(_REACHED, ((11, 0), (10, 0), (9, 0), (8, 0), (11, 1)), strict=True))
    return _place(model, inputs=slots | {'owner': Notch(8, 17, 0, 'S')},
                  outputs=slots | {'pin_img_ready': (8, 1)}, separate=False)


def _report(blueprint, report, routes=None):
    replay = BatchReplay(blueprint, report)
    report['dependency_nodes'] = replay.combinational_depth()
    if routes is not None:
        # 从调用方的公开输入出发计数。共享支撑路径仍按原生网表的最长前馈链取上界。
        paths = {}
        for name, (inputs, outputs) in routes.items():
            depths = {replay.inputs[port]: 0 for port in inputs}
            for node in replay.order:
                parents = [depths[parent] for arg in replay.nodes[node][1] for parent, _ in arg if parent in depths]
                if parents:
                    depths[node] = 1 + max(parents)
            paths[name] = {port: depths.get(replay.outputs[port], 0) for port in outputs}
        report['route_dependency_nodes'] = paths
    return blueprint, report


def build(support=None):
    """汇合四路原色行，互斥选择 K/G 参数，并按调用方发布结果。"""
    parts = {'scan': (*orient(support or build_support()), (0, 0)),
             'select': (*_arbitration(), (0, 12)),
             'accepted': (*_acceptance(), (0, 0)), 'marks': (*_reached(), (10, 0))}
    nets = {('select', name): [('scan', name)] for name in ('grounded', 'optional_top')}
    nets['scan', 'accepted'] = [('accepted', 'accepted')]
    nets.update({('scan', name): [('marks', name)] for name in _REACHED})
    nets['select', 'owner'] = [('accepted', 'owner'), ('marks', 'owner')]
    muxes = _select_row(False), _select_row(True)
    previous = 'select'
    for z, signal in enumerate(_ROWS):
        part = f'mux{z}'
        bp, report = muxes[z == 4]
        ins = {f'{name}_{signal}': report['inputs'][f'{name}_data'] for name in _ROUTES}
        ins.update({name: report['inputs'][name] for name in _ROUTES})
        parts[part] = bp, dict(report, inputs=ins), (z + 2, 12)
        nets[part, 'row'] = [('scan', signal)]
        for name in _ROUTES:
            nets[previous, name] = [(part, name)]
        previous = part
    blueprint, report = wire_in_place(parts, nets, {}, (0, 0, 11, 13), blank_cost=3)
    report.update(component='shared-support-hub-wired', request_order=list(_ROUTES), ready_requires_settled_inputs=True)
    return _report(blueprint, report)


def main():
    parser = argparse.ArgumentParser(description='生成四路共享的有线 K/G 支撑扫描枢纽')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
