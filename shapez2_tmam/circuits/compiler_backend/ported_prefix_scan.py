"""将前缀的一轮拆为半形保留判定与四列高度更新。"""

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
from .ported_support_scan import HEIGHTS, LEVELS, _decode


_RULES = Rules()
_CODES = tuple(Literal(_RULES.parse(code)) for code in ('Cu------', 'Ru------', 'Su------', 'P-------'))
_SIGNALS = ('anchor', 'loose', 'force', 'missing', 'h')
_FIELDS = tuple(f'{sig}{q}' for q in range(4) for sig in _SIGNALS)


def _front(level, *, alternate=False):
    circuit = Circuit()
    ports = _inputs(circuit, (*HEIGHTS, 'row'))
    cells = _decode(circuit, ports['row'])
    if alternate:
        # 备用切向直接重排解码列，沿用同一条原色行。
        cells = (*cells[1:], cells[0])

    def gate(op, *args):
        return circuit.add('LogicGate' + op, *args)

    loose, anchor, pin, crystal = ([circuit.add('LogicGateCompare', cell, code, config='AQ==')
                                    for cell in cells] for code in _CODES)
    heights = tuple(ports[name] for name in HEIGHTS)
    kept = [circuit.add('LogicGateCompare', Literal(level), h, config='BQ==') for h in heights]
    # 同一半形的搭档为 q ^ 1，四列同时读取更新前的高度。
    owned = [gate('Or', kept[q], gate('And', anchor[q], gate('And', kept[q ^ 1], loose[q ^ 1]))) for q in range(4)]
    pending = [gate('Not', value) for value in owned]
    outputs = {}
    for q in range(4):
        partner_supported = gate('Or', anchor[q ^ 1], crystal[q ^ 1])
        outputs.update(zip(_FIELDS[q * len(_SIGNALS):(q + 1) * len(_SIGNALS)],
                           (gate('And', anchor[q], pending[q]), gate('And', loose[q], pending[q]),
                            gate('Or', owned[q], pin[q]), gate('And', loose[q], gate('Not', partner_supported)),
                            heights[q]), strict=True))
    return _Netlist.from_circuit(circuit, ports, outputs)


def _back(level):
    circuit = Circuit()
    inputs = _inputs(circuit, _FIELDS)

    def gate(op, *args):
        return circuit.add('LogicGate' + op, *args)

    def branch(predicate, yes, no):
        first, second = gate('If', yes, predicate), gate('If', no, gate('Not', predicate))
        circuit.aliases.append((first, second))
        return first

    def lower(value, bound):
        return circuit.add('LogicGateCompare', value, Literal(bound), config='BA==')

    anchors, loose, force, missing, heights = ([inputs[f'{name}{q}'] for q in range(4)] for name in _SIGNALS)
    outputs = {}
    for q, height in enumerate(heights):
        left, right, opposite = (q - 1) % 4, (q + 1) % 4, (q + 2) % 4
        nearby = gate('Or', anchors[left], anchors[right])
        bridge = gate('Or', loose[left], loose[right])
        supported = gate('Or', nearby, gate('And', anchors[opposite], bridge))
        # 已保留的普通格已计入 force，只需对待追加的松散格检查整行支撑。
        required = gate('Or', force[q], gate('And', loose[q], gate('Not', supported)))
        # -1 的列本轮仍可参与邻列的支撑判定，自身继续返回 -1。
        failed = gate('Or', lower(height, 0), gate('And', missing[q], required))
        raise_height = gate('And', required, lower(height, level))
        outputs[HEIGHTS[q]] = branch(failed, Literal(-1), branch(raise_height, Literal(level), height))
    return _Netlist.from_circuit(circuit, inputs, outputs)


def build():
    """两块有线平台为一轮，五轮沿同一行连接。"""
    start = perf_counter()
    kind = 'Foundation_2x2'
    west, east = 2, 37
    seam = {f'{name}{q}': (8 + (q // 2) * 20 + q % 2 + 2 * (i // 3), i % 3)
            for q in range(4) for i, name in enumerate(_SIGNALS)}
    front_inputs = {name: Notch(west, *seam[name], 'W') for name in HEIGHTS}
    front_inputs['row'] = Notch(28, 2, 0, 'N')
    front_outputs = {name: Notch(east, *site, 'E') for name, site in seam.items()}
    back_inputs = {name: Notch(west, *site, 'W') for name, site in seam.items()}
    back_outputs = {name: Notch(east, *seam[name], 'E') for name in HEIGHTS}
    lanes = ((4, 0), (9, 1), (21, 0), (28, 2))
    front_lanes = tuple((y + i // 3, (z + i % 3) % 3) for y, z in lanes for i in range(len(_SIGNALS)))
    top = LEVELS[0]
    front, back = _front(top), _back(top)
    front_bp, front_layout = _layout(front, front.units(), kind, 0, 3, front_lanes, front_inputs, front_outputs,
                                     front=5, align_columns=True, route_budget=1600)
    back_bp, back_layout = _layout(back, back.units(), kind, 0, 3, lanes, back_inputs, back_outputs,
                                   front=7, align_columns=True, route_budget=1600)
    components, links = {}, []
    for role, proto, layout in (('front', front_bp, front_layout), ('back', back_bp, back_layout)):
        old_value = constant(top)
        ports = {side: {name: (0, port) for name, port in layout[side].items()} for side in ('inputs', 'outputs')}
        for i, level in enumerate(LEVELS):
            part = deepcopy(proto)
            for entry in part['BP']['Entries'][0]['B']['Entries']:
                if _kind(entry) == 'ConstantSignal' and entry.get('C') == old_value:
                    entry['C'] = constant(level)
            components[f'{role}{level}'] = part, ports, (4 * i + (2 if role == 'back' else 0), 0)
    for level in LEVELS:
        links.extend((f'front{level}', name, f'back{level}', name) for name in _FIELDS)
        if level > 1:
            links.extend((f'back{level}', name, f'front{level-1}', name) for name in HEIGHTS)
    blueprint, report = join_components(components, links)
    report.update(component='prefix_scan_unrolled', layout_seconds=round(perf_counter() - start, 4),
                  dependency_nodes=BatchReplay(blueprint, report).combinational_depth())
    return blueprint, report


def main():
    parser = argparse.ArgumentParser(description='生成五轮双板有线前缀扫描')
    parser.add_argument('--output', required=True, type=Path)
    _write_blueprint(*build(), parser.parse_args().output)


if __name__ == '__main__':
    main()
