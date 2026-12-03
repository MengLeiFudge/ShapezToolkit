"""把原生虚拟加工器端对端放在三层的两格节距上。"""

from ..circuit import Circuit, Ref
from .ported_direct_root import _inputs
from .stream_bus import BusStencil


# 双端口设备占两行。单端口设备可以紧贴布置。
_OPERATIONS = (
    ('swap', 'VirtualHalvesSwapper', 1, 0, 2, 2),
    ('rotate', 'VirtualRotator', 2, 0, 1, 1),
    ('rotate_ccw', 'VirtualRotatorCCW', 3, 0, 1, 1),
    ('cut', 'VirtualHalfCutter', 4, 0, 1, 1),
    ('pin', 'VirtualPinPusher', 5, 0, 1, 1),
    ('stack', 'VirtualStacker', 1, 1, 2, 1),
    ('crystal', 'VirtualCrystalGenerator', 3, 1, 2, 1),
    ('paint', 'VirtualPainter', 5, 1, 2, 1),
    ('unstack', 'VirtualUnstacker', 5, 2, 1, 2),
)


def operation_cell(operations=None, *, secondary=True):
    """按固定边口放置所需加工器，可只导出主结果。"""
    supported = {op[0] for op in _OPERATIONS} | {'cut_back'}
    wanted = supported if operations is None else set(operations)
    if not wanted or not wanted <= supported:
        raise ValueError(f'未知或空虚拟加工组：{sorted(wanted)}')
    active = tuple(op for op in _OPERATIONS if op[0] in wanted)
    circuit = Circuit()
    names = tuple(f'{name}_in{port}' for name, _, _, _, count, _ in active for port in range(count))
    if 'cut_back' in wanted:
        names += ('cut_back_in0',)
    ingress = _inputs(circuit, names)
    egress = {}
    stencil = BusStencil((3, 6))
    for name, kind, y, z, n_in, n_out in active:
        args = tuple(ingress[f'{name}_in{port}'] for port in range(n_in))
        gate = circuit.add(kind, *args)
        stencil.gate(circuit, gate.node, (1, y, z))
        for port, arg in enumerate(args):
            row = y - port
            key = f'{name}_in{port}'
            stencil.pad(key, arg, (0, row, z), 2)
            if port and name != 'swap':
                stencil.trace(arg, (0, row, z), (1, row, z))
                stencil.board.wire((1, row, z), arg, 1)
            else:
                stencil.board.wire((0, row, z), arg, 0)
        for port in range(n_out if secondary else 1):
            row = y - port
            key = f'{name}_out{port}'
            net = egress[key] = Ref(gate.node, port)
            stencil.pad(key, net, (2, row, z), 0)
            if port and name != 'swap':
                stencil.trace(net, (2, row, z), (1, row, z))
                stencil.board.wire((1, row, z), net, 1)
            else:
                stencil.board.wire((2, row, z), net, 2)
    if 'cut_back' in wanted:
        egress['cut_back_out0'] = _cut_back(stencil, circuit, ingress['cut_back_in0'])
    return stencil.finish(circuit, ingress, egress)


def _cut_back(stencil, circuit, value):
    # 两次旋转、切半、两次旋转。结果落在选择阵 L2 第一条数据线上。
    stencil.pad('cut_back_in0', value, (0, 3, 2), 2)
    stencil.board.wire((0, 3, 2), value, 3)
    for kind, site, turn, bend, sides in (
        ('VirtualRotator', (0, 2, 2), 3, None, ()),
        ('VirtualRotator', (0, 1, 2), 3, (0, 0, 2), (1, 0)),
        ('VirtualHalfCutter', (1, 0, 2), 0, (2, 0, 2), (2, 1)),
        ('VirtualRotator', (2, 1, 2), 1, None, ()),
        ('VirtualRotator', (2, 2, 2), 1, (2, 3, 2), (3,)),
    ):
        value = circuit.add(kind, value)
        stencil.gate(circuit, value.node, site, turn)
        if bend is not None:
            for side in sides:
                stencil.board.wire(bend, value, side)
    stencil.pad('cut_back_out0', value, (2, 3, 2), 0)
    return value
