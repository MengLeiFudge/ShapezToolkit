"""冻结胜出配方，并按 AC/BC 发令器的地址提供操作数。"""

from functools import cache

from ..circuit import Circuit, Literal, constant
from ..corner_program import CornerProgram
from .ported_direct_root import _inputs
from .spec_r3_acbc_output import OUTPUTS as ACBC_OUTPUTS, SLOTS, output_tiles
from .spec_r3_prefix_ring import RING_BANK
from .stream_bus_register import snapshot_register_cell
from .stream_bus_select import slot_select_cell
from .stream_pack import Instance, assemble_placed, compile_cell

_FIELDS = (*SLOTS, 'pins', 'ready')
_STATE = {name: f'plan_bank.out_f{i}' for i, name in enumerate(_FIELDS)}
_WIRE_FIELDS = (*SLOTS, 'pins')
INPUTS = ('run', 'capture', 'address', *(key for key in RING_BANK if key != 'copy'), *_WIRE_FIELDS)
OUTPUTS = {'value': 'plan_result.value', 'pins': _STATE['pins'], 'ready': _STATE['ready']}
_GROUPS = (range(0, 5), range(5, 10), range(10, 15), range(15, len(SLOTS)))
_RESULTS = tuple(f'plan_group{i}.value' for i in range(len(_GROUPS)))


@cache
def _commit():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'capture', 'b_load', 'ready'))
    n = CornerProgram(circuit)
    active = n.and_(p['run'], p['b_load'])
    write = n.and_(p['capture'], n.not_(p['ready']))
    return compile_cell(circuit, p, {'copy': n.and_(active, n.not_(write)), 'push': n.and_(active, write)},
                        size=(9, 8), feedback_safe=True)


@cache
def _merge():
    circuit = Circuit()
    p = _inputs(circuit, tuple(f'group{i}' for i in range(len(_GROUPS))))
    # 同一个槽地址最多命中一组，合流直接保留该组的原生信号类型。
    values = tuple(circuit.add('LogicGateIf', arg, Literal(1)) for arg in p.values())
    circuit.aliases.append(values)
    return compile_cell(circuit, p, {'value': values[0]}, size=(8, 7))


def plan_tiles(links, *, page, x, y):
    bank = Instance('plan_bank', snapshot_register_cell(len(_FIELDS)),
                    {name: links[name] for name in ('a_keep', 'a_load', 'b_keep')}
                    | {name: f'plan_commit.{name}' for name in ('copy', 'push')}
                    | {f'f{i}': links[name] for i, name in enumerate(_WIRE_FIELDS)}
                    | {f'f{len(_FIELDS) - 1}': 'plan_valid.value'})
    commit = Instance('plan_commit', _commit(), {'run': links['run'], 'capture': links['capture'],
                                               'b_load': links['push'], 'ready': _STATE['ready']})
    circuit = Circuit()
    one = circuit.add('ConstantSignal', config=constant(1))
    valid = Instance('plan_valid', compile_cell(circuit, {}, {'value': one}, size=(5, 5)), {})
    groups = tuple((Instance(f'plan_group{i}', slot_select_cell(keys), {'address': links['address']}
                             | {f'slot{j}': _STATE[SLOTS[key]] for j, key in enumerate(keys)}),
                    page, x + 11 + 11 * i, y) for i, keys in enumerate(_GROUPS))
    result = Instance('plan_result', _merge(), {f'group{i}': f'plan_group{i}.value' for i in range(len(groups))})
    return (*groups, (bank, page, x + 11, y + 16), (commit, page, x + 58, y + 14),
            (valid, page, x + 57, y + 25), (result, page, x + 55, y + 3)), OUTPUTS


def build():
    """在 run 有效时只锁存第一次 capture，停用在 B 组装载窗清空。

    计划固定后，读地址可逐相改变。ready 置位后才允许启动发令器。
    """
    tiles, outputs = plan_tiles(dict(zip(INPUTS, INPUTS, strict=True)), page=0, x=1, y=1)
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
                               route_budget=3000, route_first=(*_RESULTS, 'plan_commit.push', 'plan_commit.copy',
                                                              _STATE['ready'], _STATE[SLOTS[19]], _STATE[SLOTS[20]], *SLOTS, 'address'))
    assembly.report['components'] = {'plan': [0]}
    return assembly


def build_output():
    """把冻结计划和发令器的取数、位深与启动信号经实体板缝互接。"""
    inputs = (*[name for name in INPUTS if name != 'address'], 'copy', 'ack')
    plan_links = dict(zip(INPUTS, INPUTS, strict=True)) | {'address': ACBC_OUTPUTS['read_slot']}
    acbc_links = dict(zip(RING_BANK, RING_BANK, strict=True)) | {
        'run': OUTPUTS['ready'], 'pins': OUTPUTS['pins'], 'value': OUTPUTS['value'], 'ack': 'ack',
    }
    store, _ = plan_tiles(plan_links, page=0, x=1, y=1)
    emitter, outlets = output_tiles(acbc_links, page=1, x=0, y=0)
    outputs = {name: net for name, net in outlets.items() if name != 'read_slot'}
    assembly = assemble_placed(
        (*store, *emitter), inputs=inputs, outputs=outputs, foundation='Foundation_2x4', backfill=True,
        grid=((0, 0), (0, -1)), route_budget=3000,
        route_first=(*_RESULTS, 'plan_commit.push', 'plan_commit.copy', _STATE['ready'], _STATE[SLOTS[19]], _STATE[SLOTS[20]],
                     *SLOTS, 'acbc_cursor.out_f0', 'acbc_next.value', 'acbc_permit.active', ACBC_OUTPUTS['read_slot']),
    )
    assembly.report['components'] = {'plan': [0], 'acbc': [1]}
    return assembly
