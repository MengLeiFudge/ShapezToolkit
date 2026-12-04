"""比较四个 10 位列字，返回与 Rust I4 守卫同序的 D4 代表元。"""

from functools import cache

from ..circuit import Circuit, Ref
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq, _lt
from .ported_direct_root import _inputs
from .stream_bus_select import slot_select_cell
from .stream_dense_cells import lookup_cell
from .stream_pack import Instance, assemble_placed, compile_cell

WORD_BITS = 10
WORDS = 4
WORD_LIMIT = 1 << WORD_BITS

# (镜像, 顺时针转数)，次序即 Rust 的稳定并列次序：先原四列，再反序四列。
VARIANT_ORDER: tuple[tuple[bool, int], ...] = tuple(
    (mirror, turn) for mirror in (False, True) for turn in range(WORDS)
)
_PERMUTATIONS = tuple(tuple((WORDS - 1 - ((q + turn) % WORDS)) if mirror else ((q + turn) % WORDS)
                            for q in range(WORDS)) for mirror, turn in VARIANT_ORDER)


def _check(codes) -> tuple[int, ...]:
    values = tuple(codes)
    if len(values) != WORDS:
        raise ValueError('D4 归一化需要四个列字')
    if any(not isinstance(value, int) or not 0 <= value < WORD_LIMIT for value in values):
        raise ValueError('列字须是 0 到 1023 的整数')
    return values


def variant_codes(codes) -> tuple[tuple[int, ...], ...]:
    """按 `VARIANT_ORDER` 列出八个候选列字，供参照实现与测试向量使用。"""
    words = _check(codes)
    return tuple(tuple(words[q] for q in order) for order in _PERMUTATIONS)


def canonical_index(codes) -> int:
    """返回代表元在 `VARIANT_ORDER` 中的下标；并列取最先出现的一项。"""
    candidates = variant_codes(codes)
    return min(range(len(candidates)), key=candidates.__getitem__)


def _variant(words, index: int) -> tuple[Ref, ...]:
    """把原四列按指定候选重排，只复用同一批输入信号，不新增门。"""
    if len(words) != WORDS:
        raise ValueError('D4 归一化需要四个列字信号')
    if not 0 <= index < len(VARIANT_ORDER):
        raise ValueError('候选下标越界')
    return tuple(words[q] for q in _PERMUTATIONS[index])


def lex_less(circuit: Circuit, a, b) -> Ref:
    """四个列字按字典序比较，`a` 严格小于 `b` 时输出 1；相等时为 0。"""
    if len(a) != WORDS or len(b) != WORDS:
        raise ValueError('字典序比较需要四个列字')
    result = _lt(circuit, a[-1], b[-1])
    for high_a, high_b in zip(a[-2::-1], b[-2::-1], strict=True):
        equal = _eq(circuit, high_a, high_b)
        result = circuit.add('LogicGateOr', _lt(circuit, high_a, high_b),
                             circuit.add('LogicGateAnd', equal, result))
    return result


def _select(n: CornerProgram, condition: Ref, yes, no):
    """条件为真取 yes；两端相同时直接复用，常量端折成条件或其反相。"""
    if yes is no:
        return yes
    yes_value, no_value = n.booleans.get(yes), n.booleans.get(no)
    if (yes_value, no_value) == (1, 0):
        return condition
    if (yes_value, no_value) == (0, 1):
        return n.not_(condition)
    return n.pick(condition, yes, no)


def _step(circuit: Circuit, less: Ref, best, candidate) -> tuple[Ref, ...]:
    """串行链的比较步：`less` 为真时换成候选的 (转数, 镜像)，否则保持最优。"""
    n = CornerProgram(circuit)
    return tuple(_select(n, less, yes, no) for yes, no in zip(candidate, best, strict=True))


def rank(circuit: Circuit, words) -> tuple[Ref, Ref]:
    """返回代表元的 (转数 0..3, 镜像 0/1)；转数为整数信号，镜像为 0 或 1。"""
    if len(words) != WORDS:
        raise ValueError('D4 归一化需要四个列字信号')
    n = CornerProgram(circuit)
    level = [(_variant(words, index), n.const(VARIANT_ORDER[index][1]),
              n.const(int(VARIANT_ORDER[index][0]))) for index in range(len(VARIANT_ORDER))]
    while len(level) > 1:
        merged = []
        for left, right in zip(level[0::2], level[1::2], strict=True):
            take_right = lex_less(circuit, right[0], left[0])
            merged.append((tuple(_select(n, take_right, yes, no) for no, yes in zip(left[0], right[0], strict=True)),
                           _select(n, take_right, right[1], left[1]),
                           _select(n, take_right, right[2], left[2])))
        level = merged
    _, turn, mirror = level[0]
    return turn, mirror


@cache
def step_cell():
    """一块选择元件：比较位为真时换成候选的转数与镜像位。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('less', 'best_turn', 'best_mirror', 'cand_turn', 'cand_mirror'))
    turn, mirror = _step(circuit, inputs['less'], (inputs['best_turn'], inputs['best_mirror']),
                        (inputs['cand_turn'], inputs['cand_mirror']))
    return compile_cell(circuit, inputs, {'turn': turn, 'mirror': mirror}, size=(13, 9))


@cache
def _index_cell():
    circuit = Circuit()
    p = _inputs(circuit, ('mirror', 'turn', 'mirrored'))
    index = _choose(circuit, p['mirror'], p['mirrored'], p['turn'])
    return compile_cell(circuit, p, {'index': index}, size=(8, 7))


def reindex_tiles(columns, index, *, page, x, y, inverse=False):
    """以同一个 D4 索引向正向视图或原订单视图选列。"""
    positions = []
    outputs = {}
    for q in range(WORDS):
        prefix = f'd4_{"original" if inverse else "canonical"}{q}'
        keys = tuple((row, order.index(q) if inverse else order[q]) for row, order in enumerate(_PERMUTATIONS))
        address = Instance(f'{prefix}_slot', lookup_cell(keys, size=(5, 10), key_pad=(2, 0), result_pad=(2, 0)),
                           {'key': index})
        value = Instance(prefix, slot_select_cell(range(5)), {'address': f'{address.name}.value', 'slot4': index}
                         | {f'slot{i}': word for i, word in enumerate(columns)})
        outputs[f'word{q}'] = f'{value.name}.value'
        positions.extend(((address, page, x + 15 * q + 4, y - 11), (value, page, x + 15 * q + 7, y)))
    return tuple(positions), outputs


def build_reindex():
    """用同一 D4 索引把四列换序，再恢复到原订单列序。"""
    mirrored = Instance('d4_mirrored', lookup_cell(tuple((i, WORDS + i) for i in range(WORDS)),
                        size=(5, 8), key_pad=(2, 0), result_pad=(2, 0)), {'key': 'turn'})
    index = Instance('d4_index', _index_cell(), {'mirror': 'mirror', 'turn': 'turn', 'mirrored': 'd4_mirrored.value'})
    words = tuple(f'word{q}' for q in range(WORDS))
    transform = 'd4_index.index'
    forward, canonical = reindex_tiles(words, transform, page=0, x=3, y=17)
    reverse, restored = reindex_tiles(tuple(canonical.values()), 'd4_reindex.value', page=1, x=3, y=17, inverse=True)
    c = Circuit()
    p = _inputs(c, ('index',))
    relay = Instance('d4_reindex', compile_cell(c, p, {'value': c.add('LogicGateIf', p['index'], CornerProgram(c).const(1))},
                                               size=(6, 6)), {'index': transform})
    outputs = {'index': transform} | {f'canonical{q}': canonical[name] for q, name in enumerate(words)} | {
        f'original{q}': restored[name] for q, name in enumerate(words)
    }
    tiles = ((mirrored, 0, 57, 2), (index, 0, 65, 2), *forward, (relay, 1, 65, 2), *reverse)
    assembly = assemble_placed(tiles, inputs=('mirror', 'turn', *words),
                               outputs=outputs, foundation='Foundation_2x4', grid=((0, 0), (0, 1)), backfill=True,
                               route_first=('turn', 'mirror', *reversed(words), transform, *canonical.values()))
    assembly.report['components'] = {'d4_forward': [0], 'd4_inverse': [1]}
    return assembly
