"""按扫描游标驱动单行 Hybrid 的四角同步累积。"""

from ..circuit import Circuit, constant
from .ported_direct_root import _inputs
from .spec_r3_scan_schedule import _HYBRID_FIRST, _HYBRID_STOP, _STOP
from .stream_bus import BusStencil
from .stream_bus_register import snapshot_register_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, compile_cell, turn_cell


def _next_cell(*, rotate, initial_west=False):
    circuit = Circuit()
    inputs = _inputs(circuit, ('initial', 'current', 'take_initial', 'take_current'))
    current = inputs['current']
    if rotate:
        current = circuit.add('VirtualRotator', current)
    keep = circuit.add('LogicGateIf', current, inputs['take_current'])
    load = circuit.add('LogicGateIf', inputs['initial'], inputs['take_initial'])
    circuit.aliases.append((keep, load))
    size = (7, 6) if rotate else (6, 5)
    if rotate:
        facing = {'initial': (1, 0, 'N'), 'current': (2, 0, 'N'), 'take_initial': (4, 1, 'N'),
                  'take_current': (5, 2, 'N'), 'value': (6, 1, 'N')}
        if initial_west:
            facing['initial'] = (0, 0, 'W')
    else:
        facing = {'initial': (2, 0, 'E'), 'current': (1, 0, 'N'), 'value': (0, 2, 'N'),
                  'take_initial': (3, 1, 'N'), 'take_current': (2, 2, 'E')}
    return compile_cell(circuit, inputs, {'value': keep}, size=size, facing=facing)


def _flag_cell(step, level):
    circuit = Circuit()
    inputs = _inputs(circuit, ('key',))
    key = inputs['key']
    literal = circuit.add('ConstantSignal', config=constant(step))
    value = circuit.add('LogicGateCompare', literal, key, config='AQ==')
    stencil = BusStencil((3, 3))
    stencil.gate(circuit, literal.node, (1, 2, level), 3)
    stencil.gate(circuit, value.node, (1, 1, level), 2)
    stencil.pad('key', key, (1, 0, level), 3)
    stencil.board.wire((1, 0, level), key, 1)
    stencil.pad('value', value, (0, 1, level), 2)
    stencil.board.wire((0, 1, level), value, 0)
    return stencil.finish(circuit, inputs, {'value': value})


def hybrid_tiles(address):
    """初始化目标与保留行，四次提交后两行回到原朝向，结果保持到复位。"""
    bank = turn_cell(snapshot_register_cell(3, east_inputs=(0, 1, 2)))
    controls = {'a_keep': 'phase_a.keep', 'a_load': 'phase_a.load', 'b_keep': 'phase_b.keep',
                'copy': 'commit.copy', 'push': 'commit.push'}
    storage = Instance('hybrid_bank', bank, controls | {
        'f0': 'hybrid_acc.value', 'f1': 'hybrid_raw.value', 'f2': 'hybrid_prefix.value',
    })
    rows = _next_cell(rotate=True)
    init, advance, done = 'hybrid_init.value', 'hybrid_turn.value', 'hybrid_done.value'
    raw = Instance('hybrid_raw', rows, {'initial': 'hybrid_target', 'current': 'hybrid_bank.out_f1',
                                        'take_initial': init, 'take_current': advance})
    prefix = Instance('hybrid_prefix', _next_cell(rotate=True, initial_west=True),
                      {'initial': 'hybrid_prefix', 'current': 'hybrid_bank.out_f2',
                       'take_initial': init, 'take_current': advance})
    acc = Instance('hybrid_acc', _next_cell(rotate=False), {
        'initial': 'hybrid_merge.next_row', 'current': 'hybrid_bank.out_f0',
        'take_initial': advance, 'take_current': done,
    })
    turn = lookup_cell(((step, 1) for step in range(_HYBRID_FIRST, _HYBRID_STOP)),
                       size=(5, 8), key_pad=(0, 0), result_pad=(4, 1))
    strobes = ((Instance('hybrid_init', turn_cell(_flag_cell(_STOP - 1, 1)), {'key': address}), 0, 10, 22),
               (Instance('hybrid_turn', turn, {'key': address}), 0, 29, 25),
               (Instance('hybrid_done', _flag_cell(_HYBRID_STOP, 2), {'key': address}), 0, 9, 2))
    return (*strobes, (storage, 0, 20, 1), (raw, 0, 9, 16), (prefix, 0, 10, 26), (acc, 0, 2, 3))
