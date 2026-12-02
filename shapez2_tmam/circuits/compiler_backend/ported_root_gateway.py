"""把外部无线网关、五层拆行和根订单控制器接成原生联测件。"""

import argparse
from dataclasses import replace
from pathlib import Path

from . import _write_blueprint
from .ported_auto_scan import _BITS
from .ported_assembly import assemble
from .ported_factory_gateway import DEFAULT_DIVISOR, _channel_ports, build as build_gateway
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_layout import Notch
from .ported_order_root import build as build_root
from .ported_pin_filter import _omit_ports
from .ported_read_five import five_rows, split_rows
from .ported_tail_frame_store import _qualify_public


def build(divisor=DEFAULT_DIVISOR, *, factory_ports=False):
    gateway = build_gateway(divisor, remote_workcell=factory_ports)
    root = build_root(factory_ports=factory_ports)
    if factory_ports:
        stages, links, rows = split_rows()
        stages['layer3'] = replace(stages['layer3'], outputs={'row': Notch(9, 17, 2, 'S')})
        reader = assemble(stages, tuple(links))
        raw_rows = {z: '.'.join(port) for z, port in rows.items()}
    else:
        reader = five_rows(include_raw=True)
        raw_rows = {z: f'row{z}.raw' for z in range(5)}
    parts = {'gateway': (*orient(gateway), (0, 0)), 'reader': (*orient(reader), (8, 0)),
             'root': (*orient(root), (3, 7))}
    nets = {('gateway', 'target'): [('reader', 'layer4.target')],
            **{('gateway', name): [('root', name)] for name in ('enable', *_BITS)},
            **{('reader', field): [('root', f'root_row{z}')] for z, field in raw_rows.items()},
            **{('root', name): [('gateway', name)] for name in ('status', 'root_phase')}}
    published = {}
    if factory_ports:
        # 尾搜自身完成闭包和故障汇总，根闭包仅服务根单。
        _omit_ports(parts['root'][0], parts['root'][1]['inputs'], ('tail_capture_leaf', 'support_fault'))
        published.update({('gateway', name): name for name in ('target', 'enable', *_BITS)})
        published.update({('reader', field): f'root_row{z}' for z, field in raw_rows.items()})
    for part in ('gateway', 'root'):
        report = parts[part][1]
        report.setdefault('observe', {}).update({key: report['outputs'][key] for owner, key in nets if owner == part})
    _qualify_public(parts, nets)
    bp, report = wire_in_place(parts, nets, published, (-3, -3, 20, 16), blank_cost=2, route_attempts=96,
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
