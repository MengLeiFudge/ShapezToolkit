"""用一套递推器播种两组列对，再按原列序写入前缀环。"""

from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .spec_r3_acbc_output import _advance
from .stream_bus_register import snapshot_register_cell
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell

_CLOCK = ('a_keep', 'a_load', 'b_keep')
INPUTS = (*_CLOCK, 'push', 'run', 'cut', 'pair_done', 'left', 'right', 'prefix_done')
_PHASE = 'seed_seq_bank.out_f0'
_FIRST, _CLEAR, _SECOND = range(1, 4)
_WRITES = range(4, 8)
_READY = 8
ZERO = 'seed_seq_zero.value'
OUTPUTS = {'pair': 'seed_seq_second.value', 'pair_push': 'seed_seq_pair_push.value',
           'seed_height': 'seed_seq_height.value', 'seed': 'seed_seq_seed.value', 'seed_last': 'seed_seq_last.value',
           'prefix_push': 'seed_seq_prefix.push', 'prefix_copy': 'seed_seq_prefix.copy',
           'hybrid_start': 'seed_seq_prefix.start'}


@cache
def _control():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'waiting', 'done'))
    n = CornerProgram(circuit)
    wait = n.and_(p['waiting'], n.not_(p['done']))
    return compile_cell(circuit, p, {'hold': n.and_(p['run'], wait),
                                    'advance': n.and_(p['run'], n.not_(wait))},
                        size=(9, 8), feedback_safe=True)


@cache
def _pair_push():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'push', 'waiting'))
    return compile_cell(circuit, p, {'value': CornerProgram(circuit).and_(*p.values())}, size=(7, 7))


@cache
def _freeze():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'selected', 'done', 'window'))
    n = CornerProgram(circuit)
    want = n.and_(p['selected'], p['done'])
    window = n.and_(p['run'], p['window'])
    return compile_cell(circuit, p, {'copy': n.and_(window, n.not_(want)), 'push': n.and_(window, want)},
                        size=(9, 8), feedback_safe=True)


@cache
def _prefix_gate():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'window', 'advance', 'started'))
    n = CornerProgram(circuit)
    active = n.and_(p['run'], p['window'])
    return compile_cell(circuit, p, {'start': n.and_(p['run'], p['started']),
                                    'push': n.and_(active, p['advance']), 'copy': n.and_(active, p['started'])},
                        size=(10, 8), feedback_safe=True)


@cache
def _prefix_mode():
    circuit = Circuit()
    p = _inputs(circuit, ('seed', 'ready', 'done'))
    n = CornerProgram(circuit)
    return compile_cell(circuit, p, {'advance': n.or_(p['seed'], n.and_(p['ready'], n.not_(p['done']))),
                                    'started': n.and_(p['ready'], p['done'])}, size=(9, 8))


@cache
def _cut_key():
    circuit = Circuit()
    p = _inputs(circuit, ('cut', 'straight', 'turned'))
    return compile_cell(circuit, p, {'key': _choose(circuit, p['cut'], p['turned'], p['straight'])}, size=(7, 7))


def _lookup(name, records, height):
    return Instance(f'seed_seq_{name}', lookup_cell(tuple(records), size=(5, height), key_pad=(2, 0), result_pad=(2, 0)),
                    {'key': _PHASE})


def sequence_tiles(links, *, page, x, y):
    """每对完成后锁存两个高度。中间空出一轮复位递推器。"""
    controls = {name: links[name] for name in _CLOCK}
    first = 'seed_seq_first.value'
    second = OUTPUTS['pair']
    wanted = 'seed_seq_next.value'
    waiting = 'seed_seq_wait.value'
    gate = Instance('seed_seq_write', _control(), {'waiting': waiting, 'run': links['run'], 'done': links['pair_done']})
    pair_push = Instance('seed_seq_pair_push', _pair_push(), {'waiting': waiting, 'run': links['run'],
                                                             'push': links['push']})
    circuit = Circuit()
    zero = circuit.add('ConstantSignal', config=constant(0))
    reset = Instance('seed_seq_zero', compile_cell(circuit, {}, {'value': zero}, size=(5, 5)), {})
    select = Instance('seed_seq_change', _advance(), {'keep': 'seed_seq_write.hold', 'take': 'seed_seq_write.advance',
                                                     'current': _PHASE, 'following': wanted})
    phase = Instance('seed_seq_bank', snapshot_register_cell(1), controls | {
        'copy': ZERO, 'push': links['push'], 'f0': 'seed_seq_change.value',
    })
    prefix = Instance('seed_seq_prefix', _prefix_gate(), {'run': links['run'], 'window': links['push'],
                      'advance': 'seed_seq_mode.advance', 'started': 'seed_seq_mode.started'})
    mode = Instance('seed_seq_mode', _prefix_mode(), {'seed': OUTPUTS['seed'], 'ready': 'seed_seq_ready.value',
                                                     'done': links['prefix_done']})
    tables = (
        (_lookup('next', ((None, _FIRST), *((p, min(p + 1, _READY)) for p in range(1, _READY + 1))), 11), 1, 1),
        (_lookup('first', ((_FIRST, 1),), 6), 8, 1), (_lookup('second', ((_SECOND, 1),), 6), 15, 1),
        (_lookup('seed', ((p, 1) for p in _WRITES), 8), 22, 1),
        (_lookup('last', ((_WRITES[-1], 1),), 6), 29, 1), (_lookup('ready', ((_READY, 1),), 6), 36, 1),
        (_lookup('straight', zip(_WRITES, (0, 1, 2, 3), strict=True), 8), 43, 1),
        (_lookup('turned', zip(_WRITES, (3, 0, 1, 2), strict=True), 8), 50, 1),
    )
    key = Instance('seed_seq_key', _cut_key(), {'cut': links['cut'], 'straight': 'seed_seq_straight.value',
                                               'turned': 'seed_seq_turned.value'})
    height = Instance('seed_seq_height', slot_select_cell(range(5)), {'address': 'seed_seq_key.key', 'slot4': ZERO}
                      | {f'slot{2 * pair + q}': f'seed_seq_pair{pair}.out_f{q}' for pair in range(2) for q in range(2)})
    tiles = [*tables, (_lookup('wait', ((_FIRST, 1), (_SECOND, 1)), 6), 1, 23),
             (gate, 10, 12), (pair_push, 10, 22), (reset, 1, 15), (select, 22, 13), (phase, 22, 20),
             (mode, 57, 1), (prefix, 63, 11), (height, 58, 22), (key, 65, 22)]
    for i, selected in enumerate((first, second)):
        name = f'seed_seq_capture{i}'
        hold = Instance(name, _freeze(), {'selected': selected, 'run': links['run'],
                                          'done': links['pair_done'], 'window': links['push']})
        memory = Instance(f'seed_seq_pair{i}', snapshot_register_cell(3), controls | {
            'push': f'{name}.push', 'copy': f'{name}.copy', 'f0': links['left'], 'f1': links['right'], 'f2': ZERO,
        })
        tiles.extend(((hold, 33 + 11 * i, 11), (memory, 34 + 13 * i, 20)))
    return tuple((tile, page, x + dx, y + dy) for tile, dx, dy in tiles), OUTPUTS


def build():
    tiles, outputs = sequence_tiles(dict(zip(INPUTS, INPUTS, strict=True)), page=0, x=0, y=0)
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
                               route_budget=2800, public_sides=dict.fromkeys(_CLOCK, 'E') | {'pair_push': 'W', 'seed_height': 'E'},
                               route_first=('seed_seq_capture0.push', 'seed_seq_capture0.copy',
                                            'seed_seq_capture1.push', 'seed_seq_capture1.copy',
                                            *_CLOCK, 'push', *OUTPUTS.values(), _PHASE, 'seed_seq_change.value'))
    assembly.report['components'] = {'sequence': [0]}
    return assembly
