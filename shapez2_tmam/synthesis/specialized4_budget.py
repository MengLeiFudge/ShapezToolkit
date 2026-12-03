"""Estimate a shared 4q5l datapath from existing gate models and explicit allowances."""

import argparse
import json
from collections import Counter
from dataclasses import asdict, dataclass
from math import ceil
from pathlib import Path

from ..circuits.circuit import Circuit, Literal
from ..circuits.compiler_backend import (
    ported_closure_logic as closure,
    ported_kg_support as support,
    ported_leaf_snapshot as snapshot,
    ported_pin_crystals as crystals,
    ported_pin_landings as landings,
    ported_support_scan as scan,
)
from ..circuits.decoder_circuit import decode, decode_row, height_flags
from ..circuits.half_circuit import MaterialCell, _combine, column_admissible, half_stable
from .physics import Rules


@dataclass(frozen=True)
class Cost:
    logic: int
    devices: int

    def __add__(self, other):
        return Cost(self.logic + other.logic, self.devices + other.devices)

    def __mul__(self, copies):
        return Cost(self.logic * copies, self.devices * copies)


_R2 = {
    'retained_root': Cost(310, 482),
    'retained_entry': Cost(3476, 5076),
    'retained_tail': Cost(13786, 21376),
    'retained_top_level_auxiliaries': Cost(157, 220),
    'leaf_success_auxiliaries_logic_counted_in_error': Cost(99, 0),
    'new_halves_and_columns': Cost(931, 931),
    'new_decoder': Cost(137, 197),
    'new_decoder_literal_sites': Cost(0, 96),
    'distribution_proxy_root': Cost(310, 482),
    'distribution_proxy_leaf': Cost(782, 1126),
    'new_d4_rules': Cost(1855, 1855),
    'new_source_rom': Cost(458, 916),
}


def _count(gates):
    kinds = Counter(gate.kind for gate in gates)
    # 每个非空文字输入预留一个常量位，尚未考虑同值常量复用。
    literals = sum(isinstance(arg, Literal) and arg.value is not None for gate in gates for arg in gate.inputs)
    return Cost(sum(n for kind, n in kinds.items() if kind.startswith('LogicGate')), sum(kinds.values()) + literals)


def _model(*stages):
    return sum((_count(stage.gates.values()) for stage in stages), Cost(0, 0))


def _predicate(count, build):
    circuit = Circuit()
    fields = [MaterialCell(*(circuit.add('ConstantSignal', config='0') for _ in range(3)))
              for _ in range(count)]
    start = len(circuit.gates)
    build(circuit, fields)
    return _count(circuit.gates[start:])


def _decoder(*, serial):
    circuit = Circuit()
    target, enable = [circuit.add('ConstantSignal', config='0') for _ in range(2)]
    if serial:
        height_flags(circuit, target, enable)
        row = circuit.add('VirtualUnstacker', target)
        decode_row(circuit, row, Rules(4, 5))
    else:
        decode(circuit, target, enable, Rules(4, 5))
    return _count(circuit.gates[2:])


def kernels():
    """计数只实例化功能门网，排除测试口替身和布线。"""
    return {
        'column_a': _predicate(5, lambda c, f: column_admissible(c, tuple(f))),
        'half_stable': _predicate(10, lambda c, f: half_stable(c, tuple(zip(f[::2], f[1::2], strict=True)))),
        'decoder_unrolled': _decoder(serial=False),
        'decoder_serial': _decoder(serial=True),
        'prefix_rows': _model(closure._pack_half(True, False), closure._pack_half(True, True),
                              closure._pack_half(False, False), closure._pack_half(False, True)),
        'prefix_seed': _model(closure._order_pair(), closure._seed_layer(1), closure._seed_layer(4),
                              closure._restore_pair()),
        'prefix_support_step': _model(scan._round(1), scan._round(5)),
        'kg_ground': _model(support._ground()),
        'kg_up': _model(support._row_seed(False, False), support._row_seed(False, True)),
        'kg_down': _model(support._row_seed(True, False), support._row_seed(True, True)),
        'kg_spread_pack': _model(support._row_spread(), support._pack()),
        'kg_finish': _model(*(support._validate_row(top, back) for top in (False, True) for back in (False, True))),
        'pin_crystal_step': _model(crystals._down(True), crystals._down(False),
                                   crystals._up(True, False), crystals._up(False, True), crystals._retained()),
        'pin_cell': _model(*(fn(z, q) for fn in (landings._pick_source, landings._check_source)
                             for z, q in ((0, 0), (1, 1), (3, 3)))),
        'pin_row': _model(*(landings._row_verdict(z) for z in (0, 2, 4))),
        'ab_register_field': _model(snapshot._bank_model(1, False)),
    }


def _guard_cost(cubes):
    """按列共享 10 位掩码比较，并共享平衡树的公共支路。"""
    circuit = Circuit()
    bits = [circuit.add('ConstantSignal', config='0') for _ in range(40)]
    start = len(circuit.gates)
    tests = {}
    inverses = {}
    pairs = {}
    clauses = []
    for value, mask in cubes:
        columns = []
        for q in range(4):
            shift = 10 * q
            word_mask = (mask >> shift) & 1023
            key = q, (value >> shift) & word_mask, word_mask
            if not word_mask:
                continue
            if key not in tests:
                terms = []
                for bit in range(shift, shift + 10):
                    if not mask & (1 << bit):
                        continue
                    if value & (1 << bit):
                        terms.append(bits[bit])
                    else:
                        if bit not in inverses:
                            inverses[bit] = circuit.add('LogicGateNot', bits[bit])
                        terms.append(inverses[bit])
                tests[key] = _combine(circuit, 'LogicGateAnd', terms)
            columns.append(tests[key])
        groups = []
        for i in range(0, len(columns) - 1, 2):
            pair = columns[i], columns[i + 1]
            if pair not in pairs:
                pairs[pair] = circuit.add('LogicGateAnd', *pair)
            groups.append(pairs[pair])
        if len(columns) % 2:
            groups.append(columns[-1])
        clauses.append(_combine(circuit, 'LogicGateAnd', groups))
    _combine(circuit, 'LogicGateOr', clauses)
    return _count(circuit.gates[start:]), len(tests), len(pairs)


def _variant(k, guard, lanes, single_rows, double_rows):
    # 固定原层缓冲与尾帧不折叠，工作寄存器按活动列数分配。
    state_fields = 80 + 12 * lanes
    parts = {
        'ingress_and_ac_bc_output_reuse_proxies': _R2['distribution_proxy_root'] + _R2['distribution_proxy_leaf'],
        'original_row_decoder': k['decoder_serial'] if lanes == 1 else k['decoder_unrolled'],
        'column_and_half': (k['column_a'] + k['half_stable']) * lanes,
        'prefix_closure': k['prefix_rows'] + k['prefix_seed'] * lanes + k['prefix_support_step'],
        'kg_and_stationary': (k['kg_up'] + k['kg_down']) * lanes + k['kg_ground'] + k['kg_spread_pack'] + k['kg_finish'],
        'pin_crystals_and_landings': k['pin_crystal_step'] + k['pin_cell'] * lanes + k['pin_row'],
        'state_fields': k['ab_register_field'] * state_fields,
        'state_selection_and_branch_control_allowance': Cost(970 + 100 * lanes, 1460 + 170 * lanes),
        'pin_source_cap_inverse_and_color_bridge_allowance': Cost(1050 + 180 * lanes, 1520 + 260 * lanes),
        'd4_normalization_allowance': Cost(280, 420),
        '48_factored_d4_mask_tests': guard,
        'column_source_rom': Cost(2, 4) * (single_rows + double_rows),
    }
    cost = sum(parts.values(), Cost(0, 0))
    projection = [ceil(cost.devices * footprint / (8892 * density)) + overhead
                  for footprint, density, overhead in ((12, 0.75, 2), (16, 0.60, 4))]
    return {'lanes': lanes, 'single_rom_rows': single_rows, 'double_rom_rows': double_rows,
            'source_rom_rows': single_rows + double_rows, 'hybrid_rom_rows': 0, 'double_guard_rules': 48,
            'state_fields': state_fields, 'logic_gates': cost.logic, 'compute_devices': cost.devices,
            'projected_3x3': projection, 'parts': {name: asdict(part) for name, part in parts.items()}}


def build_budget(cubes):
    k = kernels()
    guard, tests, pairs = _guard_cost(cubes)
    return {'r2_breakdown': {name: asdict(part) for name, part in _R2.items()},
            'r2_printed_total': asdict(sum(_R2.values(), Cost(0, 0))),
            'r2_corrected_total': {'logic': 22202, 'devices': 32757},
            'measured_kernel_counts': {name: asdict(part) for name, part in k.items()},
            'guard': asdict(guard) | {'distinct_column_tests': tests, 'distinct_pairs': pairs},
            'variants': {'serial_46': _variant(k, guard, 1, 46, 12),
                         'serial_203': _variant(k, guard, 1, 203, 26),
                         'dual_203': _variant(k, guard, 2, 203, 26),
                         'quad_203': _variant(k, guard, 4, 203, 26)},
            'projection': {'occupied_locations_per_device': [12, 16], 'density': [0.60, 0.75],
                           'board_locations': 8892, 'control_and_routing_boards': [2, 4],
                           'scope': '网表原语计数加设计预留，只估算计算平台，尚未布板或验证时序。'}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('reference', type=Path, help='R2 受限制普查及 D4 入口 JSON')
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    reference = json.loads(args.reference.read_text(encoding='utf-8'))
    cubes = reference['double_recognizer']['D4']['covers']
    args.output.write_text(json.dumps(build_budget(cubes), ensure_ascii=False, indent=2) + '\n', encoding='utf-8')


if __name__ == '__main__':
    main()
