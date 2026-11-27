"""生成四象限五层零无线目标直入与直堆优先入口。"""

import argparse
from pathlib import Path
from time import perf_counter

from ..circuit import Circuit, Literal
from . import _write_blueprint, ported_direct_root, ported_pipeline
from .ported_assembly import _rotate_template, _wire_corridor
from .ported_closure_logic import stages
from .ported_direct_root import _inputs
from .ported_join import join_components
from .ported_layout import Notch, _Netlist, _build_netlist, _layout
from .ported_replay import BatchReplay


_NARROW = {
    **dict.fromkeys(('rows', 'select'), (((22, 0), (25, 1), (29, 2), (34, 0)), False)),
    **dict.fromkeys(('word0_upper', 'word1_upper', 'word2'), (((8, 0), (18, 1), (33, 0), (43, 2)), True)),
    **dict.fromkeys(('column1_0', 'column3_0'), (((10, 0), (20, 2), (30, 1), (40, 0)), False)),
}


def _place_stage(name, model, inbound, outbound):
    if name in _NARROW:
        profile, align = _NARROW[name]
        inputs = {key: Notch(2, y, z, 'W') for key, (y, z) in inbound.items()}
        outputs = {key: Notch(17, y, z, 'E') for key, (y, z) in outbound.items()}
        lanes = tuple(profile[i % len(profile)] for i in range(len(model.lane_nets)))
        try:
            return ported_pipeline._normalize(*_layout(model, model.units(), 'Foundation_1x3', 1, 2, lanes, inputs,
                                                       outputs, front=3 if align else 2, align_columns=align,
                                                       route_budget=950 if align else 900))
        except ValueError:
            pass
    if name.startswith('cut1_front'):
        wide = ported_pipeline._wide_profile(model, inbound, outbound)
        if wide is not None:
            return ported_pipeline._normalize(*wide)
    return ported_pipeline.place_stage(name, model, inbound, outbound)


def build(*, workers=1):
    """目标为空时两个状态位均为零；选中后高度按选定切向排列。"""
    return ported_pipeline.build(stages(), place=_place_stage, workers=workers)


def _board(bp, layout):
    return bp, {side: {name: (0, port) for name, port in layout[side].items()} for side in ('inputs', 'outputs')}


def _fork():
    outputs = {'direct': Notch(10, 2, 0, 'N'), 'fallback': Notch(30, 2, 0, 'N'), 'ready': Notch(8, 17, 2, 'S')}
    inputs = {'target': Notch(10, 17, 0, 'S'), 'ready': Notch(8, 2, 2, 'N')}
    bp, layout = _wire_corridor('Foundation_1x2', {'direct': 'target', 'fallback': 'target', 'ready': 'ready'},
                                inputs, outputs)
    bp['BP']['Entries'][0], layout = _rotate_template(bp['BP']['Entries'][0], layout, 1)
    return _board(bp, layout)


def _straight(kind):
    left, right = (-18, 57) if kind == 'Foundation_1x4' else (2, 17)
    return _board(*_wire_corridor(kind, {'target': 'target'}, {'target': Notch(left, 10, 0, 'W')},
                                  {'target': Notch(right, 10, 0, 'E')}))


def _route_guard():
    circuit = Circuit()
    inputs = _inputs(circuit, ('target', 'length'))
    # 直堆接单时发布正长度，拒单时长度为空。
    enabled = circuit.add('LogicGateCompare', inputs['length'], Literal(None), config='AQ==')
    outputs = {'target': circuit.add('LogicGateIf', inputs['target'], enabled), 'length': inputs['length']}
    model = _Netlist.from_circuit(circuit, inputs, outputs)
    return _board(*_build_netlist(model, platform=('Foundation_1x3', 1),
                                input_ports={'target': Notch(2, -10, 0, 'W'), 'length': Notch(8, -18, 0, 'N')},
                                output_ports={'target': Notch(17, 28, 0, 'E'), 'length': Notch(8, 37, 0, 'S')}))


def unify(closure, direct=None):
    """共用目标，直堆成功后令闭包入口为空；订单和闭包结果分别发布。"""
    direct = ported_direct_root.build(production=True) if direct is None else direct
    start = perf_counter()
    bp, report = join_components({
        'fork': (*_fork(), (-1, 0)), 'straight': (*_straight('Foundation_1x4'), (1, 1)),
        'relay': (*_straight('Foundation_1x1'), (4, 1)), 'guard': (*_route_guard(), (5, 2)),
        'direct': (*direct, (0, 0)), 'closure': (*closure, (6, 2)),
    }, (('fork', 'direct', 'direct', 'target'), ('fork', 'fallback', 'straight', 'target'),
        ('straight', 'target', 'relay', 'target'), ('relay', 'target', 'guard', 'target'),
        ('direct', 'length', 'guard', 'length'), ('guard', 'target', 'closure', 'target'),
        ('direct', 'ready', 'fork', 'ready')))
    report['inputs'] = {'target': report['inputs']['fork_target'], 'address': report['inputs']['direct_address']}
    report['outputs'] = {name.removeprefix('closure_').removeprefix('direct_').removeprefix('guard_').removeprefix('fork_'): value
                         for name, value in report['outputs'].items()}
    report['dependency_nodes'] = BatchReplay(bp, report).combinational_depth()
    report['assembly_seconds'] = round(perf_counter() - start, 4)
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层零无线双切向闭包')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--unified', type=Path, help='另导出直堆优先的合装入口')
    parser.add_argument('--jobs', type=int, default=1, help='并行布线进程数')
    args = parser.parse_args()
    try:
        result = build(workers=args.jobs)
        _write_blueprint(*result, args.output)
        if args.unified is not None:
            _write_blueprint(*unify(result), args.unified)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
