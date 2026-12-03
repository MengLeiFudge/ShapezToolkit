"""R3 扫描寄存阵的 B 组装载和首半形采样控制。"""

from ..circuit import Circuit
from ..corner_program import CornerProgram
from .ported_direct_root import _inputs
from .stream_pack import compile_cell


def scan_commit_cell(*, capture_half=False, bank_edge=False):
    circuit = Circuit()
    names = ('load', 'run', 'step')
    if capture_half:
        names += ('capture_half',)
    inputs = _inputs(circuit, names)
    n = CornerProgram(circuit)
    write = n.and_(inputs['load'], inputs['run'])
    step = inputs['step']
    outputs = {'copy': n.and_(write, n.not_(step)), 'push': n.and_(write, step)}
    if capture_half:
        # 首半形只在指定采样步随 B 组提交，其余推进拍复制旧 A 值。
        capture = n.and_(step, inputs['capture_half'])
        outputs.update(field_copy=n.and_(write, n.not_(capture)), field_push=n.and_(write, capture))
    facing = None
    if bank_edge:
        if not capture_half:
            raise ValueError('贴边装载控制需要首半形独立写入')
        facing = {'copy': (2, 1, 'W'), 'push': (7, 1, 'W'),
                  'field_copy': (1, 2, 'W'), 'field_push': (6, 2, 'W'),
                  'load': (2, 0, 'E'), 'run': (3, 0, 'E'),
                  'step': (4, 0, 'E'), 'capture_half': (5, 0, 'E')}
    return compile_cell(circuit, inputs, outputs, size=(10, 9) if capture_half else (8, 9), facing=facing)
