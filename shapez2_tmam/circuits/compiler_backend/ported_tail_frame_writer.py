"""把一个已读出的有线父帧展开成顶针、供料和堆叠包。"""

import argparse
from pathlib import Path

from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from . import ported_leaf_packets as packet
from ._leaf_clock import build_clock_strip
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _pack, _size, _wire
from ._parallel import compute_scope, ordered_map
from .ported_auto_scan import _BITS
from .ported_closure_logic import _eq, _gate, _lt
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import orient
from .ported_leaf_recipe import _ack, _build_part, _bus_publish, _bus_state, _clock, _registers
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _timing
from .ported_tail_frame_store import PUSHED_ROWS, TARGET_ROWS

BUS_INPUTS = ('run', 'reset', 'bus_address', 'bus_request', 'bus_ack')
CANDIDATES = ('cand_address', *(f'cand_{name}' for name in packet.PACKET))
_INPUTS = (*_BITS, *BUS_INPUTS, *TARGET_ROWS, *PUSHED_ROWS)
_OUTPUTS = (*CANDIDATES, 'frame_done')
_END = 11
_STATES = (('step',), ('issued', 'busy', 'ack_armed'))


def _index(c, p):
    step = p['step']
    return {'level': packet.table(c, step, (None, *(i // 2 for i in range(10)))),
            'increment': packet.table(c, step, (None, *range(2, _END + 1)))}


def _select(c, p, rows, output):
    return {output: packet.indexed(c, p['level'], tuple(p[name] for name in rows))}


def _row(c, p, back):
    def half_turn(shape):
        return c.add('VirtualRotator', c.add('VirtualRotator', shape)) if back else shape

    return {('back' if back else 'front'): half_turn(packet.call(
        c, 'tail_frame', '_missing_half', p, target=half_turn(p['target']), pushed=half_turn(p['pushed'])))}


def _instruction(c, p):
    n = CornerProgram(c)
    pin = _eq(c, p['step'], _ZERO)
    fill = n.or_(*(_eq(c, p['step'], Literal(i)) for i in range(1, _END, 2)))
    append = n.and_(_lt(c, p['step'], Literal(_END)), n.not_(n.or_(pin, fill)))
    row = packet.call(c, 'layer_methods', 'append_layer', p, lower=p['front'], upper=p['back'])
    present = n.not_(_eq(c, row, _NONE))
    return {'base': row, 'has_packet': n.or_(pin, present), 'fill': fill,
            'opcode': _choice(c, ((Literal(6), pin), (Literal(14), fill), (Literal(7), append)))}


def _step(c, p):
    n = CornerProgram(c)
    terminal = _eq(c, p['step'], Literal(_END))
    first = _eq(c, p['step'], _ZERO)
    skip = n.and_(n.not_(p['has_packet']), n.not_(p['busy']))
    advance = n.and_(n.not_(terminal), n.or_(p['retire'], skip))
    # 步 0 只发顶针，随后供料与堆叠成对推进。空层也经过两个状态，不占总线地址。
    following = _choice(c, ((_ONE, first), (p['increment'], n.not_(first))))
    return {'next_step': _choice(c, ((following, advance), (p['step'], n.not_(advance)))),
            'frame_done': n.and_(p['active'], terminal)}


def _fields(c, p):
    n = CornerProgram(c)
    outputs = _bus_publish(c, p)
    publish = outputs.pop('publish')
    fill = n.and_(publish, p['fill'])
    stack = n.and_(publish, _eq(c, p['opcode'], Literal(7)))
    return outputs | {'cand_a': _gate(c, 'If', _ZERO, n.and_(publish, n.not_(p['fill']))),
                      'cand_b': _gate(c, 'If', _ONE, stack), 'cand_destination': _gate(c, 'If', p['fill'], publish),
                      'cand_base': _gate(c, 'If', p['base'], fill), 'cand_color': _gate(c, 'If', _NONE, publish)}


def _models():
    specs = (
        ('index', ('step',), _index),
        ('target', ('level', *TARGET_ROWS), lambda c, p: _select(c, p, TARGET_ROWS, 'target')),
        ('pushed', ('level', *PUSHED_ROWS), lambda c, p: _select(c, p, PUSHED_ROWS, 'pushed')),
        ('front', ('target', 'pushed'), lambda c, p: _row(c, p, False)),
        ('back', ('target', 'pushed'), lambda c, p: _row(c, p, True)),
        ('instruction', ('step', 'front', 'back'), _instruction),
        ('ack', ('active', 'busy', 'issued', 'has_packet', 'bus_address', 'bus_request', 'bus_ack', 'ack_armed'), _ack),
        ('bus_state', ('begin', 'retire', 'bus_address', 'bus_ack', 'issued', 'busy', 'ack_armed'), _bus_state),
        ('route_step', ('step', 'retire', 'busy', 'has_packet', 'increment', 'active'), _step),
        ('fields', ('active', 'busy', 'issued', 'opcode', 'fill', 'base'), _fields),
    )
    return tuple((name, packet.part(inputs, calculate)) for name, inputs, calculate in specs)


@compute_scope()
def build():
    """导出一帧写入器。步进和回执只在八相位寄存器更新时提交。"""
    parts = {name: orient(bp) for result in ordered_map(_build_part, _models()) for name, (bp, _) in result.items()}
    clock = packet.part((*_BITS, 'run', 'reset'), _clock)
    registers = tuple((_registers(names), names) for names in _STATES)
    strip = build_clock_strip(clock, registers, packet.CLOCKS)
    left = -_size(strip)[0] - 1
    origins, nets = _graph(parts | {'clock': strip}, _INPUTS)
    local = {key: [end for end in targets if end[0] in parts] for key, targets in nets.items() if key[0] in parts}
    placed, bounds = _pack(parts, local, 41)
    placed['clock'] = *strip, (left, 0)
    right = bounds[2]
    for name, part in parts.items():
        if name.startswith('fields'):
            placed[name] = *part, (right, 2)
            right += _size(part)[0] + 1
    bounds = left - 3, bounds[1], right + 3, bounds[3]
    nets = {key: targets for key, targets in nets.items() if key[0] is not None or len(targets) > 1}
    published = {origins[name]: name for name in _OUTPUTS if origins[name] in nets}
    priority = (origins['retire'], origins['next_step'], origins['next_busy'])
    bp, report = trim_unused_wires(*_wire(placed, nets, published, bounds, LeafFloor, blank_cost=2,
                                          route_attempts=48, retries=12, priority=priority))
    report.update(component='tail-frame-writer-wired', clock=_timing(bp, report),
                  feedback_cuts=tuple(report['observe']), instructions='pin then nonempty rows bottom to top')
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线父帧六字段写入器')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
