"""单通道前缀的四列回转寄存阵。"""

from functools import cache

from ..circuit import Circuit
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .stream_bus_register import snapshot_register_cell
from .stream_pack import Instance, compile_cell


RING_BANK = ('a_keep', 'a_load', 'b_keep', 'copy', 'push')
RING_DATA = ('write_height', 'next_height', 'write_tag', 'next_tag', 'step_failed', 'clear_failed')
RING_INPUTS = (*RING_BANK, *RING_DATA)
RING_OUTPUTS = {**{f'h{q}': f'prefix_ring.out_f{q}' for q in range(4)},
                **{f'tag{q}': f'prefix_ring.out_f{q + 4}' for q in range(4)}, 'failed': 'prefix_ring.out_f8'}


@cache
def _append(*, height):
    circuit = Circuit()
    inputs = _inputs(circuit, ('head', 'next', 'write'))
    value = _choose(circuit, inputs['write'], inputs['next'], inputs['head'])
    facing = {'head': (3, 0), 'next': (4, 1), 'write': (5, 2), 'value': (3, 0)} if height else None
    return compile_cell(circuit, inputs, {'value': value}, size=(7, 7), facing=facing)


@cache
def _failed():
    circuit = Circuit()
    inputs = _inputs(circuit, ('old', 'new', 'clear'))
    n = CornerProgram(circuit)
    failed = n.and_(n.not_(inputs['clear']), n.or_(inputs['old'], inputs['new']))
    return compile_cell(circuit, inputs, {'value': failed}, size=(7, 7))


def ring_tiles(links, *, page, x, y):
    """推进时四列同时前移。四拍后恢复列序；旧列头在自己的拍内始终可读。

    准备拍只写队尾标签，应用拍只写队尾高度。装载初始高度也用连续四拍。
    copy/push 只在 B 装载窗生效；停步读出保持，停用需由调用方清空或重新装载。
    """
    ring = snapshot_register_cell(9, east_inputs=(7, 8))
    fields = {f'f{base + q}': f'prefix_ring.out_f{base + q + 1}'
              for base in (0, 4) for q in range(3)}
    fields.update(f3='height_append.value', f7='tag_append.value', f8='prefix_failed.value')
    bank = Instance('prefix_ring', ring, {name: links[name] for name in RING_BANK} | fields)
    height = Instance('height_append', _append(height=True),
                      {'head': RING_OUTPUTS['h0'], 'next': links['next_height'], 'write': links['write_height']})
    tag = Instance('tag_append', _append(height=False),
                   {'head': RING_OUTPUTS['tag0'], 'next': links['next_tag'], 'write': links['write_tag']})
    failed = Instance('prefix_failed', _failed(),
                      {'old': RING_OUTPUTS['failed'], 'new': links['step_failed'], 'clear': links['clear_failed']})
    return ((bank, page, x, y), (height, page, x + 23, y + 1), (tag, page, x + 23, y + 9),
            (failed, page, x + 23, y + 17))
