"""接通整厂 Pin 顶盖枚举与单层调度的板缝握手。"""

import argparse
from pathlib import Path

from . import _write_blueprint, ported_pin_cap_plan, ported_pin_layer_ctrl
from ._parallel import compute_scope
from .ported_auto_scan import _BITS
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_pin_enum import _timing
from .ported_pin_layer_ctrl import _PARAMETERS


@compute_scope()
def build():
    """保留顶盖参数和双向确认，供实际节点运算区驱动。"""
    cap = orient(ported_pin_cap_plan.build(synchronous=True))
    layer = orient(ported_pin_layer_ctrl.build(resume=True))
    parts = {'cap': (*cap, (0, 0)), 'layer': (*layer, (0, -5))}
    cuts = tuple(f'{part}_{name}' for part, (_, report, _) in parts.items() for name in report['observe'])
    offers = ('plan_ready', 'kind', *_PARAMETERS)
    cap[1]['observe'].update({name: cap[1]['outputs'][name] for name in offers})
    nets: dict[tuple[str | None, str], list[tuple[str, str]]] = {
        ('cap', name): [('layer', name)] for name in offers}
    nets.update({('layer', name): [('cap', name)] for name in ('plan', 'reject')})
    nets.update({(None, name): [(part, name) for part in parts] for name in (*_BITS, 'enable', 'tuple_ready')})
    published = {('layer', name): name for name in ('plan', 'reject')}
    bp, report = trim_unused_wires(*wire_in_place(parts, nets, published, (-8, -9, 21, 17), blank_cost=3))
    clock = _timing(bp, report | {'observe': {name: report['observe'][name] for name in cuts}})
    report.update(component='pin-cap-resume-linked', feedback_cuts=cuts, clock=clock)
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成支持回溯续查的 Pin 顶盖和调度总成')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
