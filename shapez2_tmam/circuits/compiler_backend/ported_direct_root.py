"""将无晶直堆的顺序扫描展开为有线组合电路。"""

import argparse
from pathlib import Path
from time import perf_counter

from ...synthesis import direct_stack
from ...synthesis.direct_recipe import direct_recipe_base_depth
from ..half_circuit import _combine
from ..circuit import Circuit, Literal, Ref, constant
from ..compiler_contract import BOOL, INT, SHAPE
from ..compiler_frontend import compile_method
from . import _write_blueprint
from ._lower import Lowering, _Value
from .ported_assembly import _PhysicalModule, _assemble
from .ported_layout import _Netlist
from .ported_replay import BatchReplay


_SOURCE = Path(direct_stack.__file__)
_LAYER = _SOURCE.with_name('layer_methods.py')
_TYPES = {'remaining': SHAPE, 'valid': BOOL, 'replay': SHAPE}


def _inputs(circuit, types):
    return {name: circuit.add('ConstantSignal', config=constant(i)) for i, name in enumerate(types)}


def _invoke(circuit, program, *signals):
    lowering = Lowering(program)
    lowering.circuit = circuit
    args = lowering.functions[program.entry].inputs
    value = lowering.invoke(program.entry, tuple(_Value(arg.type, signal)
                                                 for arg, signal in zip(args, signals, strict=True))).signal
    return circuit.add('ConstantSignal', config=constant(value.value)) if isinstance(value, Literal) else value


def _module(circuit, inputs, outputs, types, kinds, platform):
    return _PhysicalModule(_Netlist.from_circuit(circuit, inputs, outputs), types, kinds, platform, rotate=True)


def _scan(appended, *, first, seed, stability=None):
    circuit = Circuit()
    types = {'target': SHAPE}
    if not first:
        types['remaining'] = SHAPE
    if seed or not first:
        types.update(valid=BOOL, replay=SHAPE)
    inputs = _inputs(circuit, types)
    remaining = inputs['target'] if first else inputs['remaining']
    ready = None if stability is None else _invoke(circuit, stability, inputs['target'])
    valid = inputs.get('valid', Literal(1)) if ready is None else ready
    replay = inputs.get('replay', Literal(None))
    # 每轮只拆一次；顶层已经是单层，用四个象限的材料判定即可。
    split = circuit.add('VirtualUnstacker', remaining)
    row = Ref(split.node, 1)
    crystal = Literal(direct_stack.shape_literal('cu------'))
    found = []
    left = circuit.add('VirtualRotatorCCW', row)
    opposite = circuit.add('VirtualRotatorCCW', left)
    right = circuit.add('VirtualRotator', row)
    for view in (row, left, opposite, right):
        cell = circuit.add('VirtualAnalyzer', view)
        found.append(circuit.add('LogicGateCompare', cell, crystal, config='AQ=='))
    bad_01 = circuit.add('LogicGateOr', *found[:2])
    bad_23 = circuit.add('LogicGateOr', *found[2:])
    bad = circuit.add('LogicGateOr', bad_01, bad_23)
    checked = circuit.add('LogicGateAnd', valid, circuit.add('LogicGateNot', bad))
    if first and not seed:
        replayed = row
    else:
        replayed = _invoke(circuit, appended, row, replay)
    outputs = {'remaining': split, 'valid': checked, 'replay': replayed, 'target': inputs['target']}
    kinds = {**_TYPES, 'target': SHAPE}
    if ready is not None:
        outputs['ready'] = ready
        kinds['ready'] = BOOL
    return _module(circuit, inputs, outputs, types, kinds, ('Foundation_1x1', 0))


def _length(circuit, target):
    # 结晶填平空层后，剩余图形的非空位构成单调的高度码。
    filled = circuit.add('VirtualCrystalGenerator', target, Literal('color:r'))
    present = []
    for i in range(5):
        present.append(circuit.add('LogicGateCompare', filled, Literal(None), config='Bg=='))
        if i < 4:
            filled = circuit.add('VirtualUnstacker', filled)
    selected = [circuit.add('LogicGateXOr', a, b) for a, b in zip(present, present[1:])]
    flags = (circuit.add('LogicGateNot', present[0]), *selected, present[-1])
    branches = tuple(circuit.add('LogicGateIf', Literal(length), flag) for length, flag in
                     zip((0, 1, 3, 5, 7, 9), flags, strict=True))
    circuit.aliases.append(branches)
    return branches[0]


def _verdict(*, production, fallback):
    types = {'target': SHAPE, **_TYPES}
    kinds = {'accepted': BOOL, 'length': INT}
    if production:
        kinds.update(target=SHAPE, replay=SHAPE, order_length=INT)
    circuit = Circuit()
    inputs = _inputs(circuit, types)
    target, replay, valid = (inputs[name] for name in ('target', 'replay', 'valid'))
    program = compile_method(_SOURCE.read_text(encoding='utf-8'), 'direct_order_accepted', filename=str(_SOURCE))
    done = (circuit.add('LogicGateCompare', inputs['remaining'], Literal(None), config='AQ==')
            if production else Literal(1))
    outputs = {'accepted': _invoke(circuit, program, target, replay, valid, done), 'length': _length(circuit, target)}
    if production:
        outputs['length'] = circuit.add('LogicGateIf', outputs['length'], outputs['accepted'])
        outputs['replay'] = circuit.add('LogicGateIf', replay, outputs['accepted'])
        outputs['target'] = target
        outputs['order_length'] = outputs['length']
        if fallback:
            declined = circuit.add('LogicGateNot', outputs['accepted'])
            outputs['fallback'] = circuit.add('LogicGateIf', target, declined)
            kinds['fallback'] = SHAPE
    else:
        outputs.update(remaining=inputs['remaining'], valid=valid, replay=replay)
        kinds.update(_TYPES)
    return _module(circuit, inputs, outputs, types, kinds, ('Foundation_1x2', 0))


_SELECT = tuple(f'depth{i}' for i in range(5))


def _base_depths():
    types = {'target': SHAPE, 'address': INT, 'length': INT}
    circuit = Circuit()
    inputs = _inputs(circuit, types)
    addresses = {i: circuit.add('LogicGateCompare', inputs['address'], Literal(i), config='AQ==')
                 for i in (0, 1, 3, 5, 7)}
    lengths = {i: circuit.add('LogicGateCompare', inputs['length'], Literal(i), config='AQ==')
               for i in (1, 3, 5, 7, 9)}
    choices = [[] for _ in _SELECT]
    for address, ac in addresses.items():
        for length, lc in lengths.items():
            depth = direct_recipe_base_depth(address, length)
            if depth >= 0:
                choices[depth].append(circuit.add('LogicGateAnd', ac, lc))
    outputs = {name: _combine(circuit, 'LogicGateOr', group) for name, group in zip(_SELECT, choices, strict=True)}
    outputs['target'] = inputs['target']
    return _module(circuit, inputs, outputs, types, {**dict.fromkeys(_SELECT, BOOL), 'target': SHAPE},
                   ('Foundation_1x2', 0))


def _base():
    types = {'target': SHAPE, **dict.fromkeys(_SELECT, BOOL)}
    circuit = Circuit()
    inputs = _inputs(circuit, types)
    remaining = inputs['target']
    rows = []
    for name in _SELECT:
        remaining = circuit.add('VirtualUnstacker', remaining)
        rows.append(circuit.add('LogicGateIf', Ref(remaining.node, 1), inputs[name]))
    circuit.aliases.append(tuple(rows))
    return _module(circuit, inputs, {'base': rows[0]}, types, {'base': SHAPE}, ('Foundation_1x1', 0))


def build(*, initial=False, production=False, fallback=False):
    """返回五次更新后的状态、订单判定及所选生产接口。"""
    if production and initial:
        raise ValueError('生产入口从目标自定初值')
    if fallback and not production:
        raise ValueError('闭包分流需要生产入口')
    appended = compile_method(_LAYER.read_text(encoding='utf-8'), 'append_layer', filename=str(_LAYER))
    stability = (compile_method(_SOURCE.read_text(encoding='utf-8'), 'direct_replay_ready', filename=str(_SOURCE))
                 if production else None)
    scan = _scan(appended, first=False, seed=True)
    modules = {'scan0': _scan(appended, first=True, seed=initial, stability=stability),
               **{f'scan{i}': scan for i in range(1, 5)}}
    modules['order'] = _verdict(production=production, fallback=fallback)
    links = [(('scan4', k), ('order', k)) for k in modules['order'].inputs]
    for i in range(4):
        links.extend(((f'scan{i}', k), (f'scan{i+1}', k)) for k in (*_TYPES, 'target'))
    placements = {name: (i, 0, 0) for i, name in enumerate(modules)}
    if production:
        modules.update(depth=_base_depths(), stock=_base())
        placements.update(depth=(7, 0, 0), stock=(9, 0, 0))
        links.extend(((('order', 'target'), ('depth', 'target')), (('order', 'order_length'), ('depth', 'length'))))
        links.extend((('depth', k), ('stock', k)) for k in ('target', *_SELECT))
    levels = {name: {'remaining': 0, 'valid': 0, 'replay': 0, 'target': 1} for name in modules}
    blueprint, report = _assemble(modules, tuple(links), placements=placements, port_levels=levels)
    report.pop('feedback')
    report['inputs'] = {name.split('.')[-1]: spec for name, spec in report['inputs'].items()}
    report['outputs'] = {name.split('.')[-1]: spec for name, spec in report['outputs'].items()}
    report['combinational_depth'] = BatchReplay(blueprint, report).combinational_depth()
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='生成无晶直堆五步组合电路')
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--initial', action='store_true')
    parser.add_argument('--production', action='store_true')
    args = parser.parse_args()
    start = perf_counter()
    blueprint, report = build(initial=args.initial, production=args.production)
    report['layout_seconds'] = round(perf_counter() - start, 4)
    _write_blueprint(blueprint, report, args.output)


if __name__ == '__main__':
    main()
