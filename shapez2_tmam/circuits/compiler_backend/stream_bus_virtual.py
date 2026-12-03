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
    ('unstack', 'VirtualUnstacker', 1, 2, 1, 2),
)


def operation_cell():
    """每台加工器独立引出原生参数和结果，供同板选择总线消费。"""
    circuit = Circuit()
    ingress = _inputs(circuit, (f'{name}_in{port}' for name, _, _, _, count, _ in _OPERATIONS
                                for port in range(count)))
    ingress.update(_inputs(circuit, ('cut_back_in0',)))
    egress = {}
    stencil = BusStencil((3, 6))
    for name, kind, y, z, n_in, n_out in _OPERATIONS:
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
        for port in range(n_out):
            row = y - port
            key = f'{name}_out{port}'
            net = egress[key] = Ref(gate.node, port)
            stencil.pad(key, net, (2, row, z), 0)
            if port and name != 'swap':
                stencil.trace(net, (2, row, z), (1, row, z))
                stencil.board.wire((1, row, z), net, 1)
            else:
                stencil.board.wire((2, row, z), net, 2)
    # 后半切沿用四象限原生加工的两次旋转、切半、两次旋转。
    value = ingress['cut_back_in0']
    stencil.pad('cut_back_in0', value, (0, 2, 2), 2)
    stencil.board.wire((0, 2, 2), value, 1)
    for kind, site, turn, bend, sides in (
        ('VirtualRotator', (0, 3, 2), 1, None, ()),
        ('VirtualRotator', (0, 4, 2), 1, (0, 5, 2), (3, 0)),
        ('VirtualHalfCutter', (1, 5, 2), 0, (2, 5, 2), (2, 3)),
        ('VirtualRotator', (2, 4, 2), 3, None, ()),
        ('VirtualRotator', (2, 3, 2), 3, (2, 2, 2), (1,)),
    ):
        value = circuit.add(kind, value)
        stencil.gate(circuit, value.node, site, turn)
        if bend is not None:
            for side in sides:
                stencil.board.wire(bend, value, side)
    egress['cut_back_out0'] = value
    stencil.pad('cut_back_out0', value, (2, 2, 2), 0)
    return stencil.finish(circuit, ingress, egress)
