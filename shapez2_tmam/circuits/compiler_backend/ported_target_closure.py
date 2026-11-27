"""生成四象限五层零无线目标直入与直堆优先入口。"""

import argparse
from functools import cache
from pathlib import Path
from random import Random
from time import perf_counter

from ..circuit import Literal
from . import _write_blueprint, ported_direct_root
from .ported_assembly import _wire_corridor
from .ported_closure_logic import _EMPTY_HEIGHT, _model, _rotate, _select
from .ported_closure_regions import dual_scan, seed_pair, target_column
from .ported_floor_wires import orient, wire_floor
from .ported_join import join_components
from .ported_layout import Notch, _build_netlist, _layout
from .ported_replay import BatchReplay
from .ported_support_scan import HEIGHTS


def _target_source():
    def distribute(c, p):
        target = p['target']
        left = c.add('LogicGateAnd', p['a0'], p['a1'])
        right = c.add('LogicGateAnd', p['a2'], p['a3'])
        ok = c.add('LogicGateAnd', left, right)
        absent = c.add('LogicGateCompare', target, Literal(None), config='AQ==')
        present = c.add('LogicGateNot', absent)
        failed = c.add('LogicGateAnd', c.add('LogicGateNot', ok), present)
        allowed = c.add('LogicGateAnd', ok, present)
        statuses = tuple(c.add('LogicGateIf', Literal(code), flag)
                         for code, flag in ((0, allowed), (-1, failed), (_EMPTY_HEIGHT, absent)))
        c.aliases.append(statuses)
        return {f'q{q}': _rotate(c, target, q) for q in range(4)} | {'target': target, 'permit': statuses[0]}

    model = _model(('target', *(f'a{q}' for q in range(4))), distribute)
    ins = {'target': Notch(8, 2, 0, 'N')} | {f'a{q}': Notch(2, 8 + q // 2, q % 2, 'W') for q in range(4)}
    outs = {name: Notch(17, 8 + i // 2, i % 2, 'E') for i, name in enumerate(model.outputs)}
    lanes = ((8, 0), (10, 1), (10, 2))
    return _board(*_layout(model, model.units(), 'Foundation_1x1', 0, 2, lanes * 2, ins, outs,
                           front=2, align_columns=True, route_budget=480))


def _cut_select():
    model = _select(encoded_presence=True)
    ins = {f'c{cut}{h}': Notch(2, 8 + 20 * cut + q // 2, q % 2, 'W')
           for cut in range(2) for q, h in enumerate(HEIGHTS)}
    outs = {name: Notch(37, 8 + 20 * (i // 4) + i % 2, (i // 2) % 2, 'E')
            for i, name in enumerate(model.outputs)}
    return _board(*_build_netlist(model, platform=('Foundation_2x2', 0), input_ports=ins, output_ports=outs))


def _closure_nets():
    nets = {('source', f'q{q}'): [(f'column{q}', 'target')] for q in range(4)}
    nets['source', 'target'] = [('scan', 'read5_remaining')]
    nets['source', 'permit'] = [(f'seed{cut}_0', 'update1_permit') for cut in range(2)]
    for cut in range(2):
        for half in range(2):
            witness = f'seed{cut}_{half}'
            for side, label in enumerate(('left', 'right')):
                index = 2 * half + side
                q = (cut + index) % 4
                for field, suffix in (('word', ''), ('height', '_h')):
                    nets.setdefault((f'column{q}', field), []).append((witness, f'order_{label}{suffix}'))
                nets[witness, f'update1_{label}'] = [('scan', f'cut{cut}_front5_h{index}')]
        for h in HEIGHTS:
            nets['scan', f'cut{cut}_back1_{h}'] = [('select', f'c{cut}{h}')]
    for q in range(4):
        nets[f'column{q}', 'admissible'] = [('source', f'a{q}')]
    return nets


@cache
def _closure_templates():
    seeds = seed_pair(guard=True), seed_pair()
    column = target_column()
    forward = orient(column, 2)
    return {'source': _target_source(), 'select': _cut_select(),
            'scan': dual_scan(from_target=True),
            'column0': forward, 'column1': forward, 'column2': orient(column), 'column3': forward,
            **{f'seed{c}_{p}': seeds[p] for c in range(2) for p in range(2)}}


def _assemble_entry(direct=None):
    positions = {'scan': (18, 3), 'column0': (0, 0), 'column1': (0, 3),
                 'column2': (0, 6), 'column3': (18, -1), 'seed0_0': (6, 1),
                 'seed0_1': (6, 3), 'seed1_0': (6, 5), 'seed1_1': (6, 7)}
    parts = _closure_templates().copy()
    nets = _closure_nets()
    if direct is None:
        positions.update(source=(6, -1), select=(41, 6))
        seed, weight, capacity = 3260, 140, 10
    else:
        positions.update(source=(8, 0), select=(41, 3), direct=(24, 0))
        parts['direct'] = _turn_order_ports(direct)
        nets['direct', 'fallback'] = [('source', 'target')]
        seed, weight, capacity = 6124, 96, 11

    components = {name: (*part, positions[name]) for name, part in parts.items()}
    # 固定接线顺序，共用走廊中的凹口分配也可复现。
    order = list(nets.items())
    Random(seed).shuffle(order)
    bp, report = wire_floor(components, dict(order), (-1, -2, 43, 9), reuse_weight=weight, capacity=capacity)
    report['inputs'] = {name.split('_', 1)[1]: value for name, value in report['inputs'].items()}
    report['outputs'] = {name.split('_', 1)[1]: value for name, value in report['outputs'].items()}
    report['dependency_nodes'] = BatchReplay(bp, report).combinational_depth()
    return bp, report


def build():
    """同层装配四列、四个半形见证和两条组合扫描带。"""
    return _assemble_entry()


def _board(bp, layout):
    return bp, {side: {name: (0, port) for name, port in layout[side].items()} for side in ('inputs', 'outputs')}


def _turn_order_ports(direct):
    # 转开并排的长度和拒单图，给沿东西向的闭包走廊留出取值面。
    ins = {'fallback': Notch(8, 2, 2, 'N'), 'length': Notch(8, 2, 0, 'N')}
    outs = {'fallback': Notch(2, 8, 0, 'W'), 'length': Notch(9, 17, 0, 'S')}
    bridge = _board(*_wire_corridor('Foundation_1x1', {name: name for name in ins}, ins, outs))
    bp, report = join_components({'direct': (*direct, (0, 0)), 'bridge': (*bridge, (5, 1))},
                                 [('direct', name, 'bridge', name) for name in ins])
    for side in ('inputs', 'outputs'):
        report[side] = {name.split('_', 1)[1]: value for name, value in report[side].items()}
    return bp, report


def unify():
    """直堆订单板把拒单目标送入闭包，保留原订单输出。"""
    return _assemble_entry(ported_direct_root.build(production=True, fallback=True))


def main():
    parser = argparse.ArgumentParser(description='生成四象限五层零无线双切向闭包')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--unified', type=Path, help='另导出直堆优先的合装入口')
    args = parser.parse_args()
    try:
        start = perf_counter()
        blueprint, report = build()
        _write_blueprint(blueprint, report, args.output)
        print(f'{args.output.name}：{perf_counter() - start:.3f} 秒')
        if args.unified is not None:
            start = perf_counter()
            blueprint, report = unify()
            _write_blueprint(blueprint, report, args.unified)
            print(f'{args.unified.name}：{perf_counter() - start:.3f} 秒')
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
