"""把外部无线网关、五层拆行和根订单控制器接成原生联测件。"""

import argparse
from pathlib import Path

from . import _write_blueprint
from .ported_auto_scan import _BITS
from .ported_factory_gateway import DEFAULT_DIVISOR, _channel_ports, build as build_gateway
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_order_root import build as build_root
from .ported_read_five import five_rows
from .ported_tail_frame_store import _qualify_public


def build(divisor=DEFAULT_DIVISOR):
    gateway = build_gateway(divisor)
    root = build_root()
    reader = five_rows(include_raw=True)
    parts = {'gateway': (*orient(gateway), (0, 0)), 'reader': (*orient(reader), (8, 0)),
             'root': (*orient(root), (3, 7))}
    nets = {('gateway', 'target'): [('reader', 'layer4.target')],
            **{('gateway', name): [('root', name)] for name in ('enable', *_BITS)},
            **{('reader', f'row{z}.raw'): [('root', f'root_row{z}')] for z in range(5)},
            **{('root', name): [('gateway', name)] for name in ('status', 'root_phase')}}
    for part in ('gateway', 'root'):
        report = parts[part][1]
        report.setdefault('observe', {}).update({key: report['outputs'][key] for owner, key in nets if owner == part})
    _qualify_public(parts, nets)
    bp, report = wire_in_place(parts, nets, {}, (-3, -3, 20, 16), blank_cost=2, route_attempts=96,
                               check_single_input=True)
    bp, report = trim_unused_wires(bp, report)
    channels = _channel_ports(bp)
    reference = _channel_ports(gateway[0])
    if any(channels[side].keys() != reference[side].keys() for side in reference):
        raise ValueError('整件无线接口不一致')
    report.update(component='root-gateway-linked', timing=gateway[1]['timing'], root_clock=root[1]['clock'],
                  channels=gateway[1]['channels'], max_pin_budget=root[1]['max_pin_budget'],
                  feedback_cuts=('root_state_register',))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出共用时钟驱动的根订单联测蓝图')
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--divisor', type=int, default=DEFAULT_DIVISOR)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(args.divisor), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
