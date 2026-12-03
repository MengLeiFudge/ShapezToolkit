"""D4 归一化 40 位双尾针判据的可复用门网。

掩码复制自 `shapez2_tmam/synthesis/_specialized_guard.rs` 的 `DOUBLE_CUBES`，
运行时只读本模块常量，不解析 Rust 源。构造与 `specialized4_budget._guard_cost`
同构：按列共享掩码比较、共享取反位与相邻列合取，再用平衡树汇总，固定为 412 个逻辑门。
"""

from collections.abc import Sequence

from ..circuit import Circuit, Ref
from ..half_circuit import _combine

# 每项是（固定位值，固定位掩码）；四列各 10 位，按 q0 到 q3 从低位排列。
DOUBLE_CUBES: tuple[tuple[int, int], ...] = (
    (0x403403681A, 0xFFFFFF7F7F),
    (0x403403A81A, 0xFFFFFFBF7F),
    (0x46B403681A, 0xF7FFFF7F7F),
    (0x46B403A81A, 0xF7FFFFBF7F),
    (0x4AB403681A, 0xFBFFFF7F7F),
    (0x4AB403A81A, 0xFBFFFFBF7F),
    (0x76B1A4001A, 0xF7FFFFFF7F),
    (0x76B1A4681A, 0xF7FFFF7F7F),
    (0x76B1A4A81A, 0xF7FFFFBF7F),
    (0x76B404001A, 0xF7FFFFFF7F),
    (0x76B404681A, 0xF7FFFF7F7F),
    (0x76B404A81A, 0xF7FFFFBF7F),
    (0x7AB1A4001A, 0xFBFFFFFF7F),
    (0x7AB1A4681A, 0xFBFFFF7F7F),
    (0x7AB1A4A81A, 0xFBFFFFBF7F),
    (0x7AB404001A, 0xFBFFFFFF7F),
    (0x7AB404681A, 0xFBFFFF7F7F),
    (0x7AB404A81A, 0xFBFFFFBF7F),
    (0xB6B404001A, 0xF7FFFFFF7F),
    (0xB6B404681A, 0xF7FFFF7F7F),
    (0xB6B404A81A, 0xF7FFFFBF7F),
    (0xBAB404001A, 0xFBFFFFFF7F),
    (0xBAB404681A, 0xFBFFFF7F7F),
    (0xBAB404A81A, 0xFBFFFFBF7F),
    (0xC69DAA6900, 0xFFFDFFFFFF),
    (0xC69DAA691A, 0xFFFDFFFFDF),
    (0xC69DAA692A, 0xFFFDFFFFEF),
    (0xC69EAA6900, 0xFFFEFFFFFF),
    (0xC69EAA691A, 0xFFFEFFFFDF),
    (0xC69EAA692A, 0xFFFEFFFFEF),
    (0xD0100A68DA, 0xFFFFFFFFDF),
    (0xD0100A68EA, 0xFFFFFFFFEF),
    (0xD011AA68DA, 0xFFFDFFFFDF),
    (0xD011AA68EA, 0xFFFDFFFFEF),
    (0xD012AA68DA, 0xFFFEFFFFDF),
    (0xD012AA68EA, 0xFFFEFFFFEF),
    (0xD01DAA6900, 0xFFFDFFFFFF),
    (0xD01DAA691A, 0xFFFDFFFFDF),
    (0xD01DAA692A, 0xFFFDFFFFEF),
    (0xD01EAA6900, 0xFFFEFFFFFF),
    (0xD01EAA691A, 0xFFFEFFFFDF),
    (0xD01EAA692A, 0xFFFEFFFFEF),
    (0xD02DAA6900, 0xFFFDFFFFFF),
    (0xD02DAA691A, 0xFFFDFFFFDF),
    (0xD02DAA692A, 0xFFFDFFFFEF),
    (0xD02EAA6900, 0xFFFEFFFFFF),
    (0xD02EAA691A, 0xFFFEFFFFDF),
    (0xD02EAA692A, 0xFFFEFFFFEF),
)

_WIDTH = 40
_QUADRANTS = 4
_WORD_BITS = 10


def double_guard(circuit: Circuit, bits: Sequence[Ref]) -> Ref:
    """把已按 D4 归一化的 40 位列字接到双尾针判据，返回判定信号。

    `bits` 按位序给出 40 个信号，第 i 项对应列字的第 i 位，四列各 10 位。
    只新增逻辑门；调用方自己提供位信号并承担布线。
    """
    if len(bits) != _WIDTH:
        raise ValueError("双尾针判据需要 40 个按位序排列的信号")
    tested = {}
    inverted = {}
    paired = {}
    clauses = []
    for value, mask in DOUBLE_CUBES:
        columns = []
        for q in range(_QUADRANTS):
            shift = _WORD_BITS * q
            word_mask = (mask >> shift) & 1023
            if not word_mask:
                continue
            key = q, (value >> shift) & word_mask, word_mask
            if key not in tested:
                terms = []
                for bit in range(shift, shift + _WORD_BITS):
                    if not mask & (1 << bit):
                        continue
                    if value & (1 << bit):
                        terms.append(bits[bit])
                    else:
                        if bit not in inverted:
                            inverted[bit] = circuit.add('LogicGateNot', bits[bit])
                        terms.append(inverted[bit])
                tested[key] = _combine(circuit, 'LogicGateAnd', terms)
            columns.append(tested[key])
        groups = []
        for i in range(0, len(columns) - 1, 2):
            pair = columns[i], columns[i + 1]
            if pair not in paired:
                paired[pair] = circuit.add('LogicGateAnd', *pair)
            groups.append(paired[pair])
        if len(columns) % 2:
            groups.append(columns[-1])
        clauses.append(_combine(circuit, 'LogicGateAnd', groups))
    return _combine(circuit, 'LogicGateOr', clauses)
