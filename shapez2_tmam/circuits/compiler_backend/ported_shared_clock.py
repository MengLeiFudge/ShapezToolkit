"""一块主时钟经原生四路走廊驱动两套独立定步体。"""

import argparse
from collections import Counter
from pathlib import Path
from time import perf_counter

from ...mari.blueprint import Wiring, _kind
from ..foundations import TILE_SIZE
from ..compiler_frontend import compile_field_methods
from . import _write_blueprint
from .ported_assembly import _rotate_template, _wire_corridor
from .ported_auto_scan import CLOCK_CHANNEL, _BITS, _Y, build_clock
from .ported_join import join_components
from .ported_layout import Notch
from .ported_replay import BatchReplay
from .ported_state_steps import compile_state_steps


def build(first, second, *, channel=CLOCK_CHANNEL):
    """两个无内置时钟的定步体共用启停输入，保留各自的初值和结果。"""
    clock, clock_report = build_clock(channel)
    # 将横向 1×3 走廊转为纵向，时钟在西侧中间，两计算体挂在东侧首尾。
    ports = {phase: Notch(y, 17, 0, 'S') for phase, y in zip(_BITS, _Y, strict=True)}
    outputs = {f'{name}_{phase}': Notch(x + y, 2, 0, 'N')
               for name, x in (('first', -20), ('second', 20)) for phase, y in zip(_BITS, _Y, strict=True)}
    mapping = {f'{name}_{phase}': phase for name in ('first', 'second') for phase in _BITS}
    corridor, route = _wire_corridor('Foundation_1x3', mapping, ports, outputs)
    board, route = _rotate_template(corridor['BP']['Entries'][0], route, 1)
    corridor['BP']['Entries'] = [board]
    corridor_report = {side: {name: (0, port) for name, port in route[side].items()}
                       for side in ('inputs', 'outputs')}
    components = {'clock': (clock, clock_report, (-2, 0)), 'branch': (corridor, corridor_report, (0, 0))}
    links = [('clock', phase, 'branch', phase) for phase in _BITS]
    for name, (bp, report), lane in (('first', first, -1), ('second', second, 1)):
        if report.get('timing', {}).get('phase_ticks') != clock_report['timing']['phase_ticks']:
            raise ValueError(f'{name} 相长与主时钟不同')
        index, port = report['inputs']['p0']
        control = bp['BP']['Entries'][index]
        x = 1 - control.get('X', 0) - port['X'] // TILE_SIZE
        y = lane - control.get('Y', 0) - port['Y'] // TILE_SIZE
        components[name] = bp, report, (x, y)
        links.extend(('branch', f'{name}_{phase}', name, phase) for phase in _BITS)
    blueprint, report = join_components(components, links)
    report['inputs']['enable'] = report['inputs'].pop('clock_enable')
    report.update(component='shared_clock_two_workers', timing=clock_report['timing'],
                  steps={'first': first[1]['steps'], 'second': second[1]['steps']},
                  corridor_tracks_by_layer=route['tracks_by_layer'])
    wiring = Wiring(blueprint['BP'])
    radios = Counter((i, _kind(entry)) for i, entry in wiring.entries if _kind(entry).startswith('ControlledSignal'))
    if radios != {(0, 'ControlledSignalReceiver'): 6, (0, 'ControlledSignalTransmitter'): 6}:
        raise ValueError('共享蓝图必须仅由时钟板配备六收六发')
    report.update(global_receivers=6, global_transmitters=6)
    if BatchReplay(blueprint, report).local_feedback_flywires:
        raise ValueError('并发回路包含板内飞线')
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='将同签名定步方法编为两套共用主时钟的有线电路')
    parser.add_argument('source', type=Path)
    parser.add_argument('--field', action='append', required=True, metavar='字段=方法')
    parser.add_argument('--steps', nargs=2, required=True, type=int)
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    fields = {}
    for assignment in args.field:
        name, separator, method = assignment.partition('=')
        if not separator or not name or not method or name in fields:
            parser.error(f'字段格式应为不重复的 字段=方法，收到 {assignment!r}')
        fields[name] = method
    start = perf_counter()
    programs, _ = compile_field_methods(args.source, fields)
    blueprint, report = build(*(compile_state_steps(programs, steps) for steps in args.steps))
    report['layout_seconds'] = round(perf_counter() - start, 4)
    _write_blueprint(blueprint, report, args.output)


if __name__ == '__main__':
    main()
