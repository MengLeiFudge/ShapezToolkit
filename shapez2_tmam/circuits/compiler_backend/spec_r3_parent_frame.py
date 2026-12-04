"""冻结双针父目标、来源续搜地址和成员游标。

SAVE 在 B 组装载窗写入，下一次 A 组提交后 valid 随字段生效。
RESTORE 在 sample 有效且已有父帧时应答。run 拉低在装载窗清空。
调用方用父目标和续搜地址重建当前候选，再进入下一次成员枚举。
"""

from functools import cache

from ..circuit import Circuit, constant
from ..corner_program import CornerProgram
from .ported_closure_logic import _eq, _gate
from .ported_direct_root import _inputs
from .spec_r3_prefix_ring import RING_BANK
from .stream_bus_register import snapshot_register_cell
from .stream_pack import Instance, assemble_placed, compile_cell

TARGET = 'target'
SOURCES = tuple(f'source{q}' for q in range(4))
MEMBER = 'member'
_DATA = (TARGET, *SOURCES, MEMBER)
_FIELDS = (*_DATA, 'valid')
_HELD = {name: f'parent_frame.out_f{i}' for i, name in enumerate(_FIELDS)}
INPUTS = (*(name for name in RING_BANK if name != 'copy'), 'run', 'save', 'restore', 'sample', *_DATA)
OUTPUTS = {name: _HELD[name] for name in _DATA} | {'valid': 'parent_flags.valid', 'ack': 'parent_flags.ack'}


@cache
def _commit():
    """装载窗内只有保存和停用两种改写，其余窗只把 A 组复制回 B 组。"""
    circuit = Circuit()
    p = _inputs(circuit, ('run', 'window', 'save'))
    n = CornerProgram(circuit)
    write = n.and_(p['window'], p['run'], p['save'])
    clear = n.and_(p['window'], n.not_(p['run']))
    return compile_cell(circuit, p, {'copy': n.and_(p['window'], n.not_(n.or_(write, clear))),
                                     'push': n.or_(write, clear), 'write': write},
                        size=(10, 8), feedback_safe=True)


@cache
def _mask():
    """未保存时六字段都写空信号，清空沿用同一条写入路径。"""
    circuit = Circuit()
    p = _inputs(circuit, (*_DATA, 'write'))
    one = circuit.add('ConstantSignal', config=constant(1))
    outputs = {f'saved_{name}': _gate(circuit, 'If', p[name], p['write']) for name in _DATA}
    outputs['held'] = _gate(circuit, 'If', one, p['write'])
    facing = {name: (1 + i * 2, i % 3, 'S') for i, name in enumerate(_DATA)}
    facing |= {f'saved_{name}': (1 + i * 2, i % 3, 'N') for i, name in enumerate(_DATA)}
    return compile_cell(circuit, p, outputs, size=(13, 12), facing=facing | {'write': (2, 2, 'W')})


@cache
def _flags():
    circuit = Circuit()
    p = _inputs(circuit, ('held', 'restore', 'sample'))
    one = circuit.add('ConstantSignal', config=constant(1))
    valid = _eq(circuit, p['held'], one)
    return compile_cell(circuit, p, {'valid': valid, 'ack': CornerProgram(circuit).and_(
        p['restore'], p['sample'], valid)}, size=(9, 8), feedback_safe=True)


def parent_frame_tiles(links, *, page, x, y):
    """返回父帧寄存阵、写入判定、字段掩码和确认判定，供尾针总装复用。

    ``links`` 按信号名给出外部网络；装载窗取 ``links['push']``，回退请求和采样分别取
    ``links['restore']`` 与 ``links['sample']``。
    """
    bank = Instance('parent_frame', snapshot_register_cell(len(_FIELDS)),
                    {name: links[name] for name in ('a_keep', 'a_load', 'b_keep')}
                    | {'copy': 'parent_commit.copy', 'push': 'parent_commit.push'}
                    | {f'f{i}': f'parent_mask.saved_{name}' for i, name in enumerate(_DATA)}
                    | {'f6': 'parent_mask.held'})
    commit = Instance('parent_commit', _commit(), {'run': links['run'], 'window': links['push'],
                                                   'save': links['save']})
    mask = Instance('parent_mask', _mask(), {name: links[name] for name in _DATA} | {'write': 'parent_commit.write'})
    flags = Instance('parent_flags', _flags(), {'held': _HELD['valid'], 'restore': links['restore'],
                                                'sample': links['sample']})
    return ((bank, page, x + 1, y + 1), (commit, page, x + 1, y + 16),
            (mask, page, x + 14, y + 15), (flags, page, x + 30, y + 16)), OUTPUTS


def build():
    """单平台父帧样件。SAVE 在装载窗写入六个字段，下一单拉低 run 时同窗清空。"""
    tiles, outputs = parent_frame_tiles(dict(zip(INPUTS, INPUTS, strict=True)), page=0, x=2, y=2)
    assembly = assemble_placed(tiles, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
                               route_budget=2000, public_sides=dict.fromkeys(_DATA, 'S'),
                               route_first=('push', 'parent_mask.saved_source2', 'parent_mask.saved_source0', 'parent_mask.saved_target',
                                            'save', 'run', 'restore', 'sample', *_DATA, 'parent_commit.write', 'parent_commit.push', 'parent_mask.held',
                                            _HELD['valid'], *(_HELD[name] for name in _DATA),
                                            'parent_flags.ack'))
    assembly.report['components'] = {'parent_frame': [0]}
    return assembly
