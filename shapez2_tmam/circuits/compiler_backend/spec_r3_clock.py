"""把主时钟相位译成 R3 寄存阵的写入与保持选通。"""

from functools import cache

from ..circuit import Circuit
from ..corner_program import CornerProgram
from ..foundations import TILE_SIZE
from .ported_auto_scan import _BITS, _Y, build_clock
from .ported_direct_root import _inputs
from .ported_join import join_components
from .ported_pin_enum import _timing
from .stream_bus_register import snapshot_register_cell
from .stream_pack import Instance, assemble_placed, compile_cell


@cache
def _bank_a():
    circuit = Circuit()
    inputs = _inputs(circuit, _BITS)
    p0, p1, p2, armed = inputs.values()
    n = CornerProgram(circuit)
    write = n.and_(p2, n.not_(p1), p0)
    load = n.and_(armed, p2, circuit.add('LogicGateXOr', p0, p1))
    return compile_cell(circuit, inputs, {'a_keep': n.and_(armed, n.not_(write)), 'a_load': load},
                        size=(12, 10), feedback_safe=True)


@cache
def _bank_b():
    circuit = Circuit()
    inputs = _inputs(circuit, _BITS)
    p0, p1, p2, armed = inputs.values()
    n = CornerProgram(circuit)
    load = n.and_(n.not_(p2), p1)
    write = n.and_(load, n.not_(p0))
    return compile_cell(circuit, inputs, {'b_keep': n.and_(armed, n.not_(write)),
                                          'push': n.and_(armed, load), 'copy': n.const(0)},
                        size=(12, 11), feedback_safe=True)


def strobe_tiles(links, *, page, x, y):
    """armed 撤销时清除两组保持线。订单门控由 B 组输入处理。"""
    inputs = {name: links[name] for name in _BITS}
    a = Instance('phase_a', _bank_a(), inputs)
    b = Instance('phase_b', _bank_b(), inputs)
    outputs = {name: f'{tile.name}.{name}' for tile in (a, b) for name in tile.cell.outputs}
    return ((a, page, x, y), (b, page, x + 15, y)), outputs


PHASE_TICKS = 3072
_BITS_PER_CYCLE = 6
_BANK_FIELDS = (*[f'bit{i}' for i in range(_BITS_PER_CYCLE)], 'armed')
_COUNTER = {name: f'clock_bank.out_f{i}' for i, name in enumerate(_BANK_FIELDS)}


@cache
def _digit(*, first=False, last=False):
    circuit = Circuit()
    p = _inputs(circuit, ('current',) if first else ('current', 'carry_in'))
    n = CornerProgram(circuit)
    current = p['current']
    if last:
        outputs = {'next': n.or_(current, p['carry_in'])}
    elif first:
        outputs = {'next': n.not_(current)}
    else:
        carry = p['carry_in']
        outputs = {'next': circuit.add('LogicGateXOr', current, carry), 'carry': n.and_(current, carry)}
    return compile_cell(circuit, p, outputs, size=(7, 6), feedback_safe=True)


def build_divider():
    """每轮 384 刻快时钟将计数加一。高三位各相 3072 刻。"""
    clock_inputs = {name: f'fast_{name}' for name in _BITS}
    strobes, controls = strobe_tiles(clock_inputs, page=0, x=3, y=9)
    digits = []
    for i, field in enumerate(_BANK_FIELDS):
        inputs = {'current': _COUNTER[field]}
        if i == 1:
            inputs['carry_in'] = _COUNTER['bit0']
        elif i:
            inputs['carry_in'] = f'clock_digit{i - 1}.carry'
        digit = Instance(f'clock_digit{i}', _digit(first=i == 0, last=field == 'armed'), inputs)
        digits.append((digit, 0, 3 + 10 * i, 24))
    bank = Instance('clock_bank', snapshot_register_cell(len(_BANK_FIELDS)),
                    controls | {f'f{i}': f'clock_digit{i}.next' for i in range(len(digits))})
    outputs = {name: _COUNTER[f'bit{i + 3}'] for i, name in enumerate(_BITS[:3])} | {'armed': _COUNTER['armed']}
    assembly = assemble_placed((*strobes, *digits, (bank, 0, 36, 7)),
                               inputs=tuple(clock_inputs.values()), outputs=outputs,
                               foundation='Foundation_2x4', backfill=True, route_budget=2800,
                               public_sides=dict.fromkeys(clock_inputs.values(), 'W'),
                               public_levels=dict.fromkeys(clock_inputs.values(), 0),
                               public_lanes=dict(zip(clock_inputs.values(), _Y, strict=True)),
                               route_first=(*clock_inputs.values(), *controls.values(),
                                            *(f'clock_digit{i}.next' for i in range(len(_BANK_FIELDS))),
                                            *(f'clock_digit{i}.carry' for i in range(1, _BITS_PER_CYCLE))))
    assembly.report['components'] = {'divider': [0]}
    return assembly


def build_master():
    """接通十二个时钟收发端点组成的自主快钟与本地六位分频器。"""
    raw, raw_report = build_clock()
    slow = build_divider()
    # 快钟东沿与分频板西沿相邻，四根相线均以原生凹口配对。
    _, sender = raw_report['outputs']['p0']
    _, receiver = slow.report['inputs']['fast_p0']
    shift = ((sender['X'] + 5 - receiver['X']) // TILE_SIZE, (sender['Y'] - receiver['Y']) // TILE_SIZE)
    blueprint, report = join_components({'fast': (raw, raw_report, (0, 0)),
                                         'slow': (slow.document, slow.report, shift)},
                                       tuple(('fast', name, 'slow', f'fast_{name}') for name in _BITS))
    report['inputs'] = {'enable': report['inputs']['fast_enable']}
    report['outputs'] = {name: report['outputs'][f'slow_{name}'] for name in _BITS}
    report.update(components={'master': [0, 1]}, corridor_boards=[], feedback_cuts=tuple(report['observe']),
                  channels={'receivers': {}, 'transmitters': {}}, global_radio_endpoints=12,
                  timing={'phase_ticks': PHASE_TICKS, 'clock_channels': raw_report['timing']['clock_channels']})
    depth = _timing(blueprint, report)['feedback_depth']
    report['timing']['feedback_depth'] = depth
    report['master_margin'] = 3 * PHASE_TICKS - 8 * depth
    return blueprint, report
