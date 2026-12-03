"""用内部扫描步数读取冻结的五原层和两份标准半形。"""

from ..circuit import Circuit
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .spec_r3_scan_schedule import _COLUMN_STEPS, _SCAN_ROWS, _STOP
from .stream_bus_register import snapshot_register_cell
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, compile_cell

ROW_INPUTS = tuple(f'row{layer}' for layer in range(_SCAN_ROWS))
HALF_INPUTS = ('half0', 'half1')
INPUTS = (*ROW_INPUTS, *HALF_INPUTS, 'capture_order')


def _bank_write():
    circuit = Circuit()
    inputs = _inputs(circuit, ('load', 'capture'))
    load, capture = inputs.values()
    logic = CornerProgram(circuit)
    outputs = {'copy': logic.and_(load, logic.not_(capture)), 'push': logic.and_(load, capture)}
    return compile_cell(circuit, inputs, outputs, size=(7, 10), facing={
        'load': (2, 0, 'E'), 'capture': (5, 0, 'E'), 'copy': (3, 2, 'W'), 'push': (8, 2, 'W'),
    })


def _rotate_slice(*, twice):
    circuit = Circuit()
    inputs = _inputs(circuit, ('row', 'turn'))
    row, turn = inputs.values()
    rotated = circuit.add('VirtualRotatorCCW', row)
    if twice:
        rotated = circuit.add('VirtualRotatorCCW', rotated)
    return compile_cell(circuit, inputs, {'value': _choose(circuit, turn, rotated, row)}, size=(9, 8))


def _half_select():
    circuit = Circuit()
    inputs = _inputs(circuit, ('first', 'second', 'turn'))
    first, second, turn = inputs.values()
    return compile_cell(circuit, inputs, {'value': _choose(circuit, turn, second, first)}, size=(7, 7))


def _schedule(name, records, height, x, y, address):
    cell = lookup_cell(records, size=(5, height), key_pad=(2, 0), result_pad=(2, 0))
    return Instance(name, cell, {'key': address}), 0, x, y


def order_tiles(address, *, with_halves=True):
    """在同一 B 装载窗冻结原层，选层后逆时针转到 q0。"""
    fields = ROW_INPUTS + HALF_INPUTS if with_halves else ROW_INPUTS
    steps = tuple((step, *divmod(step - 1, _COLUMN_STEPS)) for step in range(1, _STOP))
    write = Instance('order_write', _bank_write(), {'load': 'phase_b.load', 'capture': 'capture_order'})
    storage = Instance('order', snapshot_register_cell(len(fields)),
                       {f'f{i}': name for i, name in enumerate(fields)}
                       | {'a_keep': 'phase_a.keep', 'a_load': 'phase_a.load', 'b_keep': 'phase_b.keep',
                          'copy': 'order_write.copy', 'push': 'order_write.push'})
    rows = Instance('order_rows', slot_select_cell(range(_SCAN_ROWS), north=not with_halves),
                    {'address': 'order_layer.value'} | {f'slot{i}': f'order.out_f{i}' for i in range(_SCAN_ROWS)})
    odd = Instance('order_rotate_odd', _rotate_slice(twice=False),
                   {'row': 'order_rows.value', 'turn': 'order_odd.value'})
    opposite = Instance('order_rotate_opposite', _rotate_slice(twice=True),
                        {'row': 'order_rotate_odd.value', 'turn': 'order_opposite.value'})
    halves = ()
    if with_halves:
        half = Instance('order_half', _half_select(), {'first': 'order.out_f5', 'second': 'order.out_f6',
                                                      'turn': 'order_opposite.value'})
        halves = ((half, 0, 62, 5),)
    tiles = (
        _schedule('order_layer', ((step, z) for step, _, z in steps if z < _SCAN_ROWS), 18, 4, 14, address),
        _schedule('order_odd', ((step, 1) for step, q, _ in steps if q % 2), 12, 15, 2, address),
        _schedule('order_opposite', (*((step, 1) for step, q, _ in steps if q >= 2), (_STOP, 1)),
                  14, 65, 15, address),
        (write, 0, 55, 16), (storage, 0, 33, 13), (rows, 0, 30, 3),
        (odd, 0, 39, 3), (opposite, 0, 50, 3), *halves,
    )
    if with_halves:
        return tiles
    # 解包与寄存阵同板，原层入口朝向南边的解包器。
    grid_sites = {'order_odd': (14, 1), 'order_write': (57, 23), 'order': (30, 11),
                  'order_rows': (30, 2), 'order_rotate_opposite': (62, 2)}
    return tuple((tile, page, *grid_sites.get(tile.name, (x, y))) for tile, page, x, y in tiles)
