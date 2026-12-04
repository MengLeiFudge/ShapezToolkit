"""共享一份来源 ROM，按列顺序枚举四列逆像载荷。"""

from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq
from .ported_direct_root import _inputs
from .spec_r3_acbc_output import _advance
from .spec_r3_rom import _RANK_COLORS, merge_source_payload, source_layout
from .stream_bus_register import snapshot_register_cell
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell, turn_cell

_CLOCK = ('a_keep', 'a_load', 'b_keep', 'push')
_WORDS = tuple(f'word{q}' for q in range(4))
_STRIDE = len(_RANK_COLORS) + 1
_VISITS = range(4 * _STRIDE)
_READY = len(_VISITS)
_END = _READY + 1
_PC = 'tuple_cursor.out_f0'
_COLUMN = 'tuple_column.value'
_PAYLOAD = 'tuple_payload.value'
INPUTS = (*_CLOCK, *_WORDS, 'run', 'double', 'advance')
OUTPUTS = {'valid': 'tuple_ready.on', 'exhausted': 'tuple_end.on',
           **{f'payload{q}': f'tuple_stack{q}.out_f0' for q in range(4)}}


def _table(name, rows, height):
    return Instance(f'tuple_{name}', lookup_cell(tuple(rows), size=(5, height), key_pad=(2, 0), result_pad=(2, 0)),
                    {'key': _PC})


@cache
def _active():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'mark'))
    return compile_cell(circuit, p, {'on': CornerProgram(circuit).and_(*p.values())}, size=(6, 5))


@cache
def _permit():
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'ready', 'advance'))
    n = CornerProgram(circuit)
    wait = n.and_(p['ready'], n.not_(p['advance']))
    return compile_cell(circuit, p, {'keep': n.and_(p['run'], wait), 'take': n.and_(p['run'], n.not_(wait))},
                        size=(8, 7), feedback_safe=True)


@cache
def _result():
    circuit = Circuit()
    p = _inputs(circuit, ('payload', 'following', 'back'))
    empty = circuit.add('ConstantSignal', config=constant(None))
    hit = circuit.add('LogicGateCompare', p['payload'], empty, config='Bg==')
    return compile_cell(circuit, p, {'choice': _choose(circuit, hit, p['following'], p['back'])},
                        size=(9, 8), feedback_safe=True)


@cache
def _constant(value):
    circuit = Circuit()
    return compile_cell(circuit, {}, {'value': circuit.add('ConstantSignal', config=constant(value))}, size=(5, 5))


@cache
def _capture(q):
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'window', 'column', 'payload'))
    n = CornerProgram(circuit)
    hit = circuit.add('LogicGateCompare', p['payload'], n.const(None), config='Bg==')
    take = n.and_(_eq(circuit, p['column'], n.const(q)), hit)
    enabled = n.and_(p['run'], p['window'])
    return compile_cell(circuit, p, {'copy': n.and_(enabled, n.not_(take)), 'push': n.and_(enabled, take)},
                        size=(11, 9), feedback_safe=True)


@cache
def _relay():
    circuit = Circuit()
    p = _inputs(circuit, ('payload',))
    value = circuit.add('LogicGateIf', p['payload'], CornerProgram(circuit).const(1))
    return compile_cell(circuit, p, {'value': value}, size=(6, 5))


@cache
def _page_guard():
    circuit = Circuit()
    p = _inputs(circuit, ('word', 'double', 'allowed'))
    n = CornerProgram(circuit)
    permit = n.or_(n.not_(p['double']), p['allowed'])
    return compile_cell(circuit, p, {'word_out': circuit.add('LogicGateIf', p['word'], permit)},
                        size=(9, 8))


def _layout(*, decoded=False):
    rom, _, _, _ = source_layout(with_guard=decoded, column_payload=decoded)
    word_input = 'tuple_page.word_out' if decoded else 'tuple_word.value'
    links = {'word': word_input, 'rank_color': 'tuple_rank.value'}
    tiles = [(Instance(tile.name, tile.cell, {k: links.get(net, net) for k, net in tile.inputs.items()}), page, x, y)
             for tile, page, x, y in rom]
    if decoded:
        page_guard = Instance('tuple_page', _page_guard(), {'word': 'tuple_word.value', 'double': 'double',
                                                            'allowed': 'guard.allowed'})
        tiles.append((page_guard, 0, 58, 10))
    tables = (
        ('column', ((pc, pc // _STRIDE) for pc in _VISITS), 24),
        ('rank', ((pc, f'color:{_RANK_COLORS[pc % _STRIDE]}') for pc in _VISITS if pc % _STRIDE < len(_RANK_COLORS)), 20),
        ('next', ((pc, pc // _STRIDE * _STRIDE + _STRIDE) for pc in _VISITS), 24),
        ('resume', ((pc, pc + 1) for pc in _VISITS if pc % _STRIDE < len(_RANK_COLORS)), 20),
        ('back', ((None, 4), (_END, 5), (_READY, 3), *((pc, pc // _STRIDE - 1 if pc >= _STRIDE else 5)
                                                      for pc in _VISITS)), 26),
        ('ready_flag', ((_READY, 1),), 6), ('end_flag', ((_END, 1),), 6),
    )
    tiles.extend((_table(name, rows, h), 1, 1 + 7 * i, 1) for i, (name, rows, h) in enumerate(tables))
    blank = 'tuple_word_zero.value' if decoded else 'tuple_zero.value'
    word = Instance('tuple_word', slot_select_cell(range(5)), {'address': _COLUMN, 'slot4': blank}
                    | {f'slot{i}': signal for i, signal in enumerate(_WORDS)})
    if decoded:
        tiles.append((Instance('tuple_word_zero', _constant(0), {}), 0, 56, 21))
    back = Instance('tuple_resume_at', slot_select_cell(range(6)),
                    {'address': 'tuple_back.value', 'slot4': 'tuple_zero.value', 'slot5': 'tuple_end_key.value'}
                    | {f'slot{q}': f'tuple_stack{q}.out_f1' for q in range(4)})
    result = Instance('tuple_state', _result(), {'payload': _PAYLOAD, 'following': 'tuple_next.value',
                                                'back': 'tuple_resume_at.value'})
    permit = Instance('tuple_permit', _permit(), {'run': 'run', 'ready': 'tuple_ready_flag.value', 'advance': 'advance'})
    mux = Instance('tuple_mux', _advance(), {'current': _PC, 'following': 'tuple_state.choice',
                                             'keep': 'tuple_permit.keep', 'take': 'tuple_permit.take'})
    clock = {name: name for name in _CLOCK[:-1]}
    cursor = Instance('tuple_cursor', turn_cell(snapshot_register_cell(1)), clock | {'copy': 'tuple_zero.value', 'push': 'push',
                                                                          'f0': 'tuple_mux.value'})
    tiles.append((word, 0, 63, 21) if decoded else (word, 1, 39, 12))
    tiles.extend(((back, 1, 47, 12), (result, 1, 54, 10), (permit, 1, 64, 9),
                  (mux, 1, 8, 26), (cursor, 1, 60, 19), (Instance('tuple_payload', _relay(), {'payload': 'main.value'}), 1, 38, 22),
                  (Instance('tuple_zero', _constant(0), {}), 1, 46, 22),
                  (Instance('tuple_end_key', _constant(_END), {}), 1, 49, 1),
                  (Instance('tuple_ready', _active(), {'run': 'run', 'mark': 'tuple_ready_flag.value'}), 1, 57, 1),
                  (Instance('tuple_end', _active(), {'run': 'run', 'mark': 'tuple_end_flag.value'}), 1, 65, 1)))
    for q in range(4):
        capture = Instance(f'tuple_capture{q}', _capture(q), {'run': 'run', 'window': 'push',
                                                              'column': _COLUMN, 'payload': _PAYLOAD})
        store = Instance(f'tuple_stack{q}', snapshot_register_cell(3), clock | {
            'copy': f'{capture.name}.copy', 'push': f'{capture.name}.push', 'f0': _PAYLOAD,
            'f1': 'tuple_resume.value', 'f2': 'tuple_zero.value',
        })
        tiles.extend(((capture, 2, 2 + 16 * q, 2), (store, 2, 2 + 16 * q, 16)))
    return tuple(tiles)


def build(*, decoded=False):
    """保留每列的当前载荷和下一地址。

    运行时保持四列词和 ROM 页不变。valid 后在 B 装载窗给 advance 一次脉冲。
    耗尽保持到停用，停用时在 B 装载窗清空游标与载荷。
    decoded 使用 D4 归一后的四列词检查 I4 守卫，并输出四层材料标记列。
    """
    tiles = _layout(decoded=decoded)
    outputs = OUTPUTS if not decoded else {**{name: OUTPUTS[name] for name in ('valid', 'exhausted')},
                                           **{f'column{q}': OUTPUTS[f'payload{q}'] for q in range(4)}}
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
                               route_budget=3400, grid=((0, 0), (1, 0), (1, 1)),
                               route_first=('tuple_rank.value', 'tuple_word.value',
                                            *(f'tuple_stack{q}.out_f1' for q in range(4)),
                                            *_CLOCK, _PC, 'tuple_mux.value', 'main.value', _PAYLOAD, _COLUMN,
                                            'tuple_resume.value'))
    merge_source_payload(assembly, tiles)
    if decoded:
        assembly.report['source_columns'] = dict(order='D4-canonical', empty='Cu', solid='Ru', pin='Su', crystal='Wu')
    assembly.report['components'] = {'source': [0], 'iterator': [1], 'tuple_stack': [2]}
    return assembly
