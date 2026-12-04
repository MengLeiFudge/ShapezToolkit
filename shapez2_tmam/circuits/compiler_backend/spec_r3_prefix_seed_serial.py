"""用一套含晶种子递推电路依次处理两列的五个原层。"""

from functools import cache

from ..circuit import Circuit, constant
from .ported_closure_logic import _choose, _eq, _gate
from .ported_direct_root import _inputs
from .spec_r3_prefix_ring import RING_BANK
from .spec_r3_prefix_seed_step import seed_step_tiles
from .stream_bus_register import snapshot_register_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell, turn_cell

_FIELDS = ('low', 'high', 'required', 'candidate', 'supported', 'level')
_STATE = {name: f'seed_bank.out_f{i}' for i, name in enumerate(_FIELDS)}
INPUTS = (*RING_BANK, 'low', 'high', 'initial_required', 'ceiling')
OUTPUTS = {'required': _STATE['required'], 'level': _STATE['level'], 'done': 'seed_control.done'}


@cache
def _control():
    circuit = Circuit()
    inputs = _inputs(circuit, ('level', 'copy', 'push'))
    level, copy, push = inputs.values()
    zero = circuit.add('ConstantSignal', config=constant(0))
    done = _eq(circuit, level, zero)
    hold = _gate(circuit, 'And', push, done)
    outputs = {'done': done, 'copy_out': _gate(circuit, 'Or', copy, hold),
               'push_out': _gate(circuit, 'And', push, _gate(circuit, 'Not', done))}
    return compile_cell(circuit, inputs, outputs, size=(10, 9), feedback_safe=True,
                        facing={'level': (1, 1), 'copy': (3, 0), 'push': (6, 0)})


@cache
def _initial_field(kind):
    circuit = Circuit()
    fields = ('boot', 'next') if kind in ('candidate', 'supported') else ('boot', 'next', 'initial')
    inputs = _inputs(circuit, fields)
    if kind in ('candidate', 'supported'):
        value = -1 if kind == 'candidate' else 0
        initial = circuit.add('ConstantSignal', config=constant(value))
    else:
        initial = inputs['initial']
    output = _choose(circuit, inputs['boot'], initial, inputs['next'])
    return compile_cell(circuit, inputs, {'value': output}, size=(7, 7), feedback_safe=True)


def build():
    """接收已按最高含晶层排序的两列，较高列的上界保持到 done。

    copy 和 push 只在 B 装载窗有效。两者同时撤销一轮清空状态。
    下一次 push 装载两列、初始保留高度和第五层游标，之后五次 push 逐层递推。
    required 为 -1 时表示晶体区间缺少支撑见证，调用方应拒绝该切向。
    """
    step, updates = seed_step_tiles(_STATE | {'ceiling': 'ceiling'}, page=0, x=1, y=1)
    controls = {name: name for name in RING_BANK} | {
        name: f'seed_control.{name}_out' for name in ('copy', 'push')
    }
    bank = Instance('seed_bank', turn_cell(snapshot_register_cell(6)), controls | {
        f'f{i}': f'seed_load_{name}.value' for i, name in enumerate(_FIELDS[:-1])
    } | {'f5': 'seed_level.value'})
    control = Instance('seed_control', _control(), {'level': _STATE['level'], 'copy': 'copy', 'push': 'push'})
    level = Instance('seed_level', lookup_cell(((None, 5), *((n, n - 1) for n in range(1, 6))),
                                               size=(5, 9), key_pad=(2, 0), result_pad=(2, 0)),
                     {'key': _STATE['level']})
    boot = Instance('seed_boot', lookup_cell(((None, 1),), size=(5, 6), key_pad=(2, 0), result_pad=(2, 0)),
                    {'key': _STATE['level']})
    sources = {'low': 'low', 'high': 'high', 'required': 'initial_required'}
    sites = ((1, 10), (1, 18), (15, 18), (15, 42), (24, 28))
    fields = tuple((Instance(f'seed_load_{name}', _initial_field(name),
                             {'boot': 'seed_boot.value', 'next': updates[name]}
                             | ({'initial': sources[name]} if name in sources else {})), 0, x, y)
                   for name, (x, y) in zip(_FIELDS[:-1], sites, strict=True))
    assembly = assemble_placed(
        (*fields, (bank, 0, 8, 27), (control, 0, 2, 41), (level, 0, 33, 9), (boot, 0, 39, 10), *step),
        inputs=INPUTS, outputs=OUTPUTS, foundation='Foundation_3x3', backfill=True, route_budget=3000,
        public_sides={'copy': 'W', 'push': 'W'}, public_levels={'copy': 0, 'push': 0},
        route_first=('seed_load_required.value', 'initial_required', 'seed_compare.linked',
                     'push', 'copy', 'a_keep', 'a_load', 'b_keep', 'seed_control.copy_out', 'seed_control.push_out',
                     'ceiling', 'seed_witness_low.plain', 'seed_below_low.usable',
                     *updates.values(), _STATE['supported'], _STATE['level'],
                     *(_STATE[name] for name in ('required', 'candidate', 'low', 'high'))),
    )
    assembly.report['components'] = {'seed': [0]}
    return assembly
