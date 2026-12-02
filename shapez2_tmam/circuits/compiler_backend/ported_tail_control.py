"""用板缝飞线连接尾部搜索调度和父帧存储。"""

import argparse
from functools import partial
from pathlib import Path

from . import _write_blueprint, ported_tail_frame_store, ported_tail_search_ctrl
from ._leaf_floor import LeafFloor
from ._leaf_layout import _wire
from ._parallel import compute_scope
from .ported_auto_scan import _BITS
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import _end, _notch, _shift, orient
from .ported_pin_enum import _timing
from .ported_pin_filter import _board, _side_lines, _wire_corridor


def _external_faces():
    rows = range(5)
    write = (*ported_tail_frame_store.PUSHED_ROWS,
             *(field for group in ported_tail_frame_store.CURSORS.values() for field in group),
             *(f'child_row{z}' for z in rows), *(f'node_row{z}' for z in rows),
             'preflight_ready', 'preflight_ok', 'preflight', 's_ready', 's_exhausted', 's_enable',
             's_advance', 'pin_proof', 'pin_exhausted', 'skip_start', 'pin_fault', 'support_fault',
             'pin_enable', 'proof_missed', 'remaining_pins', 'node_eligible')
    root = (*(f'root_row{z}' for z in rows), 'enable', 'frame_hold', 'budget')
    read = (*(f'parent_{kind}{z}' for kind in ('target', 'pushed') for z in rows),
            'frame_valid', 'frame_count', 'replay_read', 'exhausted', 'fault')
    # 整厂布置时整体旋转 180°，运算区接西，成功路径接东。
    return dict.fromkeys(write, 0) | dict.fromkeys(root, 1) | dict.fromkeys(read, 2) | dict.fromkeys(_BITS, 3)


class _TailFloor(LeafFloor):
    def edge_candidates(self, indices, references):
        for candidate in super().edge_candidates(indices, references):
            if self.face is None or candidate[3] == self.face:
                yield candidate


def _clock_branch(frames):
    tile, face, *_ = _end(frames, 'inputs', _BITS[0])
    inputs = {name: _notch(3, 8 + i, 2) for i, name in enumerate(_BITS)}
    outputs = {f'frame_{name}': _notch((face + 2) % 4, *_end(frames, 'inputs', name)[2:]) for name in _BITS}
    outputs.update({name: _notch(0, 8 + i, 0) for i, name in enumerate(_BITS)})
    aliases = {name: name.removeprefix('frame_') for name in outputs}
    return (*_board(*_wire_corridor('Foundation_1x1', aliases, inputs, outputs)), _shift(tile, face))


@compute_scope()
def build(*, publish_rows=False, split_edges=False):
    """合装共用八相位接口的调度器与两槽帧存储。"""
    publish_rows = publish_rows or split_edges
    control = orient(ported_tail_search_ctrl.build(synchronous=publish_rows, split_edges=split_edges))
    frames = orient(ported_tail_frame_store.build(synchronous=publish_rows, split_edges=split_edges), int(split_edges))
    frame_origin = (-5, 17) if split_edges else (0, 11)
    parts = {'control': (*control, (0, 0)), 'frames': (*frames, frame_origin)}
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
    faces = _external_faces() if split_edges else {}
    if split_edges:
        parts['clock'] = _clock_branch(parts['frames'])
        # 帧侧分支落在组件内缝，主干从边界进来再分到两组寄存器。
        parts['clock_in'] = (*orient(_side_lines(_BITS), 1), (-5, -5))
        first = (*(('clock_in', name) for name in _BITS), *(('clock', name) for name in _BITS),
                 *((None, f'root_row{z}') for z in range(5)))
        for name in _BITS:
            del nets[None, name]
            nets['clock_in', name] = [('clock', name)]
            nets['clock', name] = [('control', name)]
            nets['clock', f'frame_{name}'] = [('frames', name)]
        for owner, (_, ports, _) in parts.items():
            for name in sorted(ports['inputs'].keys() & faces.keys()):
                if (_end(parts[owner], 'inputs', name)[1] != faces[name]
                        and not any((owner, name) in sinks for sinks in nets.values())):
                    nets[None, name] = [(owner, name)]
            for name in sorted(ports['outputs'].keys() & faces.keys()):
                if (owner, name) not in nets and _end(parts[owner], 'outputs', name)[1] != faces[name]:
                    nets[owner, name] = []
                    published[owner, name] = name
        bounds = (-11, -6, 30, 38)
        floor_factory = partial(_TailFloor, faces=faces, use_jumps=False)
        bp, report = _wire(parts, nets, published, bounds, floor_factory, blank_cost=1,
                           route_attempts=60, retries=12, priority=first, check_single_input=False)
    else:
        bp, report = wire_in_place(parts, nets, published, (-2, -2, 26, 18), blank_cost=2,
                                   route_attempts=96, check_single_input=True)
    bp, report = trim_unused_wires(bp, report)
    if split_edges:
        component = bp, report, (0, 0)
        for side in ('inputs', 'outputs'):
            for name in report[side]:
                if name in faces and _end(component, side, name)[1] != faces[name]:
                    raise ValueError(f'尾控接口 {name} 朝向错误')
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
    parser.add_argument('--split-edges', action='store_true', help='按运算、根控、父帧和时钟分边引出接口')
    args = parser.parse_args()
    try:
        _write_blueprint(*build(publish_rows=args.publish_rows, split_edges=args.split_edges), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
