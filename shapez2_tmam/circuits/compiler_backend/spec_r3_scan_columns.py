"""Fold the four sampled columns into one field of the scan bank."""

from functools import cache

from ..circuit import Circuit
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .spec_r3_prefix import _nullable_pair
from .spec_r3_scan_schedule import _COLUMN_STEPS, _STOP
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, compile_cell

PACKED_COLUMNS = 'bank.out_f4'


@cache
def _append_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('old', 'word'))
    old, word = (circuit.add('VirtualRotatorCCW', value) for value in inputs.values())
    return compile_cell(circuit, inputs, {'value': _nullable_pair(circuit, old, word)}, size=(9, 8),
                        facing={'old': (3, 1, 'W'), 'word': (5, 0, 'E'), 'value': (6, 1, 'N')})


@cache
def _write_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('old', 'new', 'sample'))
    value = _choose(circuit, inputs['sample'], inputs['new'], inputs['old'])
    return compile_cell(circuit, inputs, {'value': value}, size=(7, 7))


def capture_tiles(address, word, *, page):
    """Both terms turn before joining, so q0..3 are aligned on the fourth capture."""
    verdicts = range(_COLUMN_STEPS, _STOP, _COLUMN_STEPS)
    schedule = lookup_cell(((step, 1) for step in verdicts), size=(5, 8),
                           key_pad=(1, 0), result_pad=(2, 0))
    sample = Instance('columns_sample', schedule, {'key': address})
    append = Instance('columns_append', _append_cell(), {'old': PACKED_COLUMNS, 'word': word})
    write = Instance('columns_write', _write_cell(), {
        'old': PACKED_COLUMNS, 'new': 'columns_append.value', 'sample': 'columns_sample.value',
    })
    return ((sample, page, 63, 1), (append, page, 31, 25), (write, page, 23, 21))
