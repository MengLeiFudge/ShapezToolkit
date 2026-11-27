"""迁移整厂当前节点分组的 q3 候选材料字与顶针许可。"""

import argparse
from pathlib import Path
from time import perf_counter

from ..circuit import Circuit, Literal, constant
from ..compiler_contract import BOOL, INT, SHAPE
from ..compiler_frontend.pin_source_words import _marker, _rotate
from ..half_circuit import _combine
from . import _write_blueprint
from .ported_assembly import _PhysicalModule, _assemble
from .ported_layout import _Netlist
from .ported_replay import BatchReplay


_INPUT_CHANNELS = {**{f'candidate{z}': 1703513 + z for z in range(5)}, 's_ready': 1704802,
                   **{f'cell{z}q{q}': 1705500 + 4 * z + q for z in (3, 4) for q in range(4)},
                   **{f'crystal{z}': 1705520 + z for z in range(3)}, 'all_columns_a': 1705530,
                   **{f'limit{q}': 1703509 + q for q in range(4)}}
_OUTPUT_CHANNELS = {'word_q3': 1701845, 'eligible': 1705356}


def _inputs(circuit, types):
    return {name: circuit.add('ConstantSignal', config=constant(i)) for i, name in enumerate(types)}


def _module(circuit, inputs, outputs, types, kinds):
    model = _Netlist.from_circuit(circuit, inputs, outputs)
    return _PhysicalModule(model, types, kinds, ('Foundation_1x1', 0), rotate=True)


def _word(start, stop, *, first=False, last=False):
    circuit = Circuit()
    types = dict.fromkeys((f'candidate{z}' for z in range(start, stop)), SHAPE)
    if not first:
        types['lower'] = SHAPE
    if last:
        types['s_ready'] = BOOL
    inputs = _inputs(circuit, types)
    markers = [_marker(circuit, _rotate(circuit, inputs[f'candidate{z}'], 3)) for z in range(start, stop)]
    word = inputs.get('lower')
    for marker in markers:
        word = marker if word is None else circuit.add('VirtualStacker', word, marker)
    assert word is not None
    field = 'partial'
    if last:
        ready = circuit.add('LogicGateCompare', inputs['s_ready'], Literal(1), config='AQ==')
        word = circuit.add('LogicGateIf', word, ready)
        field = 'word_q3'
    return _module(circuit, inputs, {field: word}, types, {field: SHAPE})


def _crystals():
    circuit = Circuit()
    cells = tuple(f'cell{z}q{q}' for z in (3, 4) for q in range(4))
    flags = tuple(f'crystal{z}' for z in range(3))
    types = {**dict.fromkeys(cells, INT), **dict.fromkeys(flags, BOOL)}
    inputs = _inputs(circuit, types)
    tests = [circuit.add('LogicGateCompare', inputs[name], Literal(3), config='AQ==') for name in cells]
    exists = _combine(circuit, 'LogicGateOr', [*tests, *(inputs[name] for name in flags)])
    return _module(circuit, inputs, {'has_crystal': exists}, types, {'has_crystal': BOOL})


def _eligibility():
    circuit = Circuit()
    limits = tuple(f'limit{q}' for q in range(4))
    types = {'all_columns_a': BOOL, 'has_crystal': BOOL, **dict.fromkeys(limits, INT)}
    inputs = _inputs(circuit, types)
    nonnegative = [circuit.add('LogicGateCompare', inputs[name], Literal(0), config='Ag==') for name in limits]
    eligible = _combine(circuit, 'LogicGateAnd', [inputs['all_columns_a'], inputs['has_crystal'], *nonnegative])
    return _module(circuit, inputs, {'eligible': eligible}, types, {'eligible': BOOL})


def build():
    """保持 factory-v1 原有的外部信号，合并原组三个晶体中转频道。"""
    modules = {'bottom': _word(0, 2, first=True), 'middle': _word(2, 4), 'top': _word(4, 5, last=True),
               'crystals': _crystals(), 'eligibility': _eligibility()}
    links = ((('bottom', 'partial'), ('middle', 'lower')), (('middle', 'partial'), ('top', 'lower')),
             (('crystals', 'has_crystal'), ('eligibility', 'has_crystal')))
    placements = {'bottom': (0, 0, 0), 'middle': (1, 0, 0), 'top': (2, 0, 0), 'crystals': (1, 1, 0),
                  'eligibility': (2, 1, 0)}
    blueprint, report = _assemble(modules, links, placements=placements)
    report.pop('feedback')
    report['inputs'] = {name.split('.')[-1]: spec for name, spec in report['inputs'].items()}
    report['outputs'] = {name.split('.')[-1]: spec for name, spec in report['outputs'].items()}
    report['legacy_ports'] = {'inputs': _INPUT_CHANNELS, 'outputs': _OUTPUT_CHANNELS}
    report['combinational_depth'] = BatchReplay(blueprint, report).combinational_depth()
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='导出整厂尾针当前节点的有线材料字与总许可')
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    start = perf_counter()
    blueprint, report = build()
    report['layout_seconds'] = round(perf_counter() - start, 4)
    _write_blueprint(blueprint, report, args.output)


if __name__ == '__main__':
    main()
