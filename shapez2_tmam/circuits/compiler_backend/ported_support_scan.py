"""有线五轮支撑扫描。每层以同一组旧高度判定四个新增格。"""

import argparse
from copy import deepcopy
from pathlib import Path
from time import perf_counter

from ...mari.blueprint import _kind
from ...synthesis.physics import Rules
from ..circuit import Circuit, Literal, constant
from . import _write_blueprint
from .ported_direct_root import _inputs
from .ported_join import join_components
from .ported_layout import Notch, _Netlist, _layout
from .ported_replay import BatchReplay


HEIGHTS = ('h0', 'h1', 'h2', 'h3')
LEVELS = (5, 4, 3, 2, 1)
_RULES = Rules()
_CODES = tuple(Literal(_RULES.parse(code)) for code in ('Cu------', 'Ru------', 'Su------'))


def _decode(circuit, row):
    left = circuit.add('VirtualRotatorCCW', row)
    opposite = circuit.add('VirtualRotatorCCW', left)
    right = circuit.add('VirtualRotator', row)
    return tuple(circuit.add('VirtualAnalyzer', view) for view in (row, left, opposite, right))


def _stack_step(circuit, heights, parts, level):
    def gate(op, *args):
        return circuit.add('LogicGate' + op, *args)

    def eq(value, goal):
        return circuit.add('LogicGateCompare', value, goal, config='AQ==')

    def lt(a, b):
        return circuit.add('LogicGateCompare', a, b, config='BA==')

    def either(a, b):
        return gate('Or', a, b)

    def both(a, b):
        return gate('And', a, b)

    def neg(a):
        return gate('Not', a)

    def choose(condition, yes, no):
        left, right = gate('If', yes, condition), gate('If', no, neg(condition))
        circuit.aliases.append((left, right))
        return left

    loose, anchor, pin = ([eq(part, code) for part in parts] for code in _CODES)
    new = [lt(height, level) for height in heights]
    available_anchor = [both(active, value) for active, value in zip(new, anchor, strict=True)]
    available_loose = [both(active, value) for active, value in zip(new, loose, strict=True)]
    result = []
    for q, height in enumerate(heights):
        left, right, across = (q - 1) % 4, (q + 1) % 4, (q + 2) % 4
        high = either(available_anchor[left], available_anchor[right])
        bridge = either(available_loose[left], available_loose[right])
        unsupported = either(pin[q], both(loose[q], neg(either(high, both(available_anchor[across], bridge)))))
        result.append(choose(both(new[q], unsupported), level, height))
    return result


def _round(level):
    circuit = Circuit()
    ports = _inputs(circuit, (*HEIGHTS, 'row'))
    heights = tuple(ports[name] for name in HEIGHTS)
    values = _stack_step(circuit, heights, _decode(circuit, ports['row']), Literal(level))
    return _Netlist.from_circuit(circuit, ports, dict(zip(HEIGHTS, values, strict=True)))


def build_stack():
    """展开五轮相同拓扑，只改每轮的高度常量。"""
    start = perf_counter()
    kind = 'Foundation_2x3'
    prototype_level = LEVELS[0]
    model = _round(prototype_level)
    inputs = {name: Notch(-18, 8 + q, 1, 'W') for q, name in enumerate(HEIGHTS)}
    inputs['row'] = Notch(-18, 30, 0, 'W')
    outputs = {name: Notch(37, 28 + q, 1, 'E') for q, name in enumerate(HEIGHTS)}
    prototype, report = _layout(model, model.units(), kind, 0, 4, ((4, 0), (10, 1), (16, 2), (23, 1)),
                                inputs, outputs, front=3, align_columns=True, route_budget=1900)
    ports = {side: {name: (0, port) for name, port in report[side].items()} for side in ('inputs', 'outputs')}
    components = {}
    for i, level in enumerate(LEVELS):
        part = deepcopy(prototype)
        for entry in part['BP']['Entries'][0]['B']['Entries']:
            if _kind(entry) == 'ConstantSignal' and entry.get('C') == constant(prototype_level):
                entry['C'] = constant(level)
        components[f'row{level}'] = part, ports, (3 * i, i)
    links = [(f'row{level}', name, f'row{level - 1}', name) for level in LEVELS[:-1] for name in HEIGHTS]
    blueprint, report = join_components(components, links)
    report.update(component='stack_scan_unrolled', layout_seconds=round(perf_counter() - start, 4))
    report['dependency_nodes'] = BatchReplay(blueprint, report).combinational_depth()
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='生成五轮有线支撑扫描')
    parser.add_argument('--output', required=True, type=Path)
    args = parser.parse_args()
    _write_blueprint(*build_stack(), args.output)


if __name__ == '__main__':
    main()
