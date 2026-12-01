"""用板缝飞线连接尾部搜索调度和父帧存储。"""

import argparse
from pathlib import Path

from . import _write_blueprint, ported_tail_frame_store, ported_tail_search_ctrl
from .ported_auto_scan import _BITS
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_pin_enum import _timing


def build(*, publish_rows=False):
    """合装共用八相位接口的调度器与两槽帧存储。"""
    control = orient(ported_tail_search_ctrl.build(synchronous=publish_rows))
    frames = orient(ported_tail_frame_store.build(synchronous=publish_rows))
    parts = {'control': (*control, (0, 0)), 'frames': (*frames, (0, 11))}
    frames[1]['observe'].update({name: frames[1]['inputs'][name] for name in (*_BITS, 'enable', 'capture',
                                                                             'write_depth', 'read_depth')})
    nets: dict[tuple[str | None, str], list[tuple[str, str]]] = {
        (None, name): [('control', name), ('frames', name)] for name in _BITS}
    for source, sink in (('frame_enable', 'enable'), ('capture', 'capture'), ('write_depth', 'write_depth'),
                         ('read_depth', 'read_depth')):
        nets['control', source] = [('frames', sink)]
    for name in ('frame_valid', *ported_tail_frame_store.CURSORS):
        nets['frames', name] = [('control', name)]
    for z in range(5):
        nets['control', f'node_row{z}'] = [('frames', f'target_row{z}')]
        nets['frames', f'parent_target{z}'] = [('control', f'parent_target{z}')]
    published = {('frames', name): name for name in ('frame_valid', *ported_tail_frame_store.CURSORS,
                                                     *(f'parent_target{z}' for z in range(5)))}
    if publish_rows:
        # 帧保存与尾部预检共用调度器选择后的原层五行。
        published.update({('control', f'node_row{z}'): f'node_row{z}' for z in range(5)})
    bp, report = wire_in_place(parts, nets, published, (-2, -2, 26, 18), blank_cost=2,
                               route_attempts=96, check_single_input=True)
    bp, report = trim_unused_wires(bp, report)
    cuts = tuple(f'control_{name}' for name in control[1]['feedback_cuts'])
    report.update(component='tail-search-control-linked', phases=control[1]['phases'], feedback_cuts=cuts,
                  frames=frames[1]['frames'], max_depth=control[1]['max_depth'],
                  max_pin_budget=control[1]['max_pin_budget'], feedback_cut_min_nodes=32,
                  clock=_timing(bp, report | {'observe': {name: report['observe'][name] for name in cuts}}))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出已接父帧存储的有线尾部搜索控制')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--publish-rows', action='store_true', help='引出尾部运算区共用的当前节点五行')
    args = parser.parse_args()
    try:
        _write_blueprint(*build(publish_rows=args.publish_rows), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
