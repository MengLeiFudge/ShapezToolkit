"""按共享前缀的四列高度，逐原层累积四角 Hybrid 差分。"""

from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq
from .ported_direct_root import _inputs
from .spec_r3_hybrid import PORTS, hybrid_corner_cell, hybrid_merge_cell
from .spec_r3_hybrid_loop import _next_cell
from .spec_r3_prefix import HEIGHTS, retained_tiles
from .spec_r3_prefix_ring import RING_BANK
from .spec_r3_scan_path import _seam_bus
from .spec_r3_target import bounded_peel_cell
from .stream_bus_register import snapshot_register_cell
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, compile_cell, turn_cell

_LEVELS = range(1, 6)
_STEPS = 6
_INIT = range(1, 31, _STEPS)
_WRITE = range(6, 31, _STEPS)
_DONE = 31
_PC = 'hybrid_pc.out_f0'
_BANK = tuple(f'hybrid_row_state.out_f{i}' for i in range(3))
OUTPUTS = {f'hybrid{z}': f'hybrid_result.out_f{z}' for z in range(5)} | {'hybrid_ready': 'hybrid_cycle.ready'}


@cache
def _cycle():
    circuit = Circuit()
    p = _inputs(circuit, ('start', 'window', 'pc'))
    n = CornerProgram(circuit)
    return compile_cell(circuit, p, {'push': n.and_(p['start'], p['window']),
                                    'ready': n.and_(p['start'], _eq(circuit, p['pc'], n.const(_DONE))),
                                    'zero': n.const(0)}, size=(9, 8), feedback_safe=True)


@cache
def _store(address):
    circuit = Circuit()
    p = _inputs(circuit, ('pc', 'old', 'delta'))
    write = _eq(circuit, p['pc'], circuit.add('ConstantSignal', config=constant(address)))
    facing = {'pc': (0, 0, 'N'), 'old': (2, 1, 'N'), 'delta': (4, 2, 'N'), 'value': (4, 1, 'S')}
    return compile_cell(circuit, p, {'value': _choose(circuit, write, p['delta'], p['old'])},
                        size=(7, 7), feedback_safe=True, facing=facing)


@cache
def _top_delta():
    circuit = Circuit()
    p = _inputs(circuit, ('delta', 'optional'))
    value = circuit.add('LogicGateIf', p['delta'], circuit.add('LogicGateNot', p['optional']))
    return compile_cell(circuit, p, {'value': value}, size=(5, 4),
                        facing={'delta': (0, 0, 'N'), 'optional': (2, 0, 'N'), 'value': (2, 0, 'S')})


@cache
def _prefix_mode():
    circuit = Circuit()
    p = _inputs(circuit, ('mask', 'crystal'))
    mask = circuit.add('LogicGateIf', p['mask'], p['crystal'])
    return compile_cell(circuit, p, {'value': mask}, size=(8, 6),
                        facing={'mask': (7, 2, 'S'), 'crystal': (2, 1, 'N'), 'value': (5, 1, 'S')})


@cache
def _start_row():
    circuit = Circuit()
    p = _inputs(circuit, ('row', 'level', 'crystal'))
    bottom = _eq(circuit, p['level'], circuit.add('ConstantSignal', config=constant(1)))
    upper = circuit.add('LogicGateNot', bottom)
    need_delta = circuit.add('LogicGateOr', p['crystal'], upper)
    return compile_cell(circuit, p, {'value': circuit.add('LogicGateIf', p['row'], need_delta)}, size=(8, 7))


def _table(name, values, size):
    return Instance(name, lookup_cell(tuple(values), size=size, key_pad=(1, 0), result_pad=(3, 0)), {'key': _PC})


def _result_tiles(clock, page):
    sites = ((2, 16), (11, 16), (20, 16), (2, 25), (11, 25))
    keep = tuple((Instance(f'hybrid_store{z}', _store(address), {'pc': _PC, 'old': OUTPUTS[f'hybrid{z}'],
                           'delta': 'hybrid_top.value' if z == 4 else _BANK[2]}), page, *site)
                 for z, (address, site) in enumerate(zip(_WRITE, sites, strict=True)))
    result = Instance('hybrid_result', snapshot_register_cell(5), clock
                      | {f'f{z}': f'hybrid_store{z}.value' for z in range(5)})
    return ((result, page, 12, 1), *keep)


def plan_hybrid_tiles(links, *, page, result_page):
    """消费完整原色目标与前缀快照。收到 start 后，每六轮冻结一条差分行。

    调用方保持 target 和晶体标记到 ready。无晶前缀保留底层，
    含晶前缀按闭包的四列高度选择保留格。可选顶层不生成上料。
    """
    active = 'hybrid_cycle.push'
    zero = 'hybrid_cycle.zero'
    init = 'hybrid_row_init.value'
    spin = 'hybrid_row_spin.value'
    cycle = Instance('hybrid_cycle', _cycle(), {'start': links['start'], 'window': links['push'], 'pc': _PC})
    clock = {name: links[name] for name in ('a_keep', 'a_load', 'b_keep')} | {'push': active, 'copy': zero}
    next_pc = _table('hybrid_pc_next', ((None, 1), *((i, min(i + 1, _DONE)) for i in range(1, _DONE + 1))), (10, 16))
    pc = Instance('hybrid_pc', snapshot_register_cell(1), clock | {'f0': 'hybrid_pc_next.value'})
    level = _table('hybrid_row_level', zip(_INIT, _LEVELS, strict=True), (5, 8))
    start = _table('hybrid_row_init', ((i, 1) for i in _INIT), (5, 8))
    advance = _table('hybrid_row_spin', ((i, 1) for lo, hi in zip(_INIT, _WRITE, strict=True) for i in range(lo + 1, hi)),
                     (10, 12))
    target = links['target']
    rows = {}
    tiles = []
    for height in range(5, 1, -1):
        tag = f'hybrid_peel{height}'
        tiles.append((Instance(tag, bounded_peel_cell(height), {'target': target}), 1 + (5 - height) * 9, 1))
        rows[f'slot{height - 1}'] = f'{tag}.row'
        target = f'{tag}.remaining'
    raw = Instance('hybrid_row_choice', slot_select_cell(_LEVELS),
                   {'address': 'hybrid_row_level.value', 'slot0': target} | rows)
    projection = tuple((tile, p, x, y + (5 if tile.name == 'prefix_projection' else 0))
                       for tile, p, x, y in retained_tiles(tuple(links[name] for name in HEIGHTS),
                                                          'hybrid_row_level.value', page=page, x=1, y=12))
    rotate = _next_cell(rotate=True)
    material = Instance('hybrid_material', _prefix_mode(), {'mask': 'prefix_projection.value',
                                                           'crystal': links['crystal']})
    start_row = Instance('hybrid_start_row', _start_row(), {'row': 'hybrid_row_choice.value',
                         'level': 'hybrid_row_level.value', 'crystal': links['crystal']})
    raw_next = Instance('hybrid_rotate_raw', rotate, {'initial': 'hybrid_start_row.value', 'current': _BANK[0],
                                                    'take_initial': init, 'take_current': spin})
    kept_next = Instance('hybrid_rotate_mask', rotate, {'initial': 'hybrid_material.value', 'current': _BANK[1],
                                                      'take_initial': init, 'take_current': spin})
    corner = Instance('hybrid_corner', hybrid_corner_cell(), dict(zip(PORTS, _BANK[:2], strict=True)))
    merge = Instance('hybrid_join', hybrid_merge_cell(compact=True), {'previous': _BANK[2], 'corner': 'hybrid_corner.hybrid_corner'})
    acc = Instance('hybrid_accumulate', _next_cell(rotate=False), {'initial': 'hybrid_join.next_row', 'current': zero,
                                                                  'take_initial': spin, 'take_current': init})
    state = Instance('hybrid_row_state', turn_cell(snapshot_register_cell(3)), clock | {'f0': 'hybrid_rotate_raw.value',
                     'f1': 'hybrid_rotate_mask.value', 'f2': 'hybrid_accumulate.value'})
    top = Instance('hybrid_top', _top_delta(), {'delta': _BANK[2], 'optional': links['optional_top']})
    rising = ('a_keep', 'a_load', 'b_keep')
    lanes = {name: (2 * i, i) for i, name in enumerate(rising)}
    relay = Instance('hybrid_result_clock', _seam_bus(lanes, southbound=rising), {name: clock[name] for name in rising})
    results = _result_tiles(clock | {name: f'hybrid_result_clock.{name}_out' for name in rising}, result_page)
    tiles.extend(((raw, 39, 1), (next_pc, 1, 26), (pc, 13, 25), (level, 1, 43),
                  (start, 46, 1), (advance, 23, 25), (cycle, 35, 12),
                  (raw_next, 37, 22), (kept_next, 46, 22), (corner, 37, 30), (merge, 45, 30),
                  (acc, 46, 12), (top, 48, 17), (state, 44, 38), (relay, 25, 39),
                  (material, 26, 12), (start_row, 12, 42)))
    return (*projection, *((tile, page, tx, ty) for tile, tx, ty in tiles), *results), OUTPUTS
