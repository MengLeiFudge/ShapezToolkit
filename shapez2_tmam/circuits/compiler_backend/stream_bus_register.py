"""在三个建筑层直排叶端 A/B 冻结寄存器。"""

from ..circuit import Ref
from .ported_leaf_snapshot import _bank_model
from .stream_bus import BusStencil
from .stream_netlist import circuit_from_model


# 控制名、门位、旋转位。东侧五条控制线共用到三个字段。
_GATES = (('a_keep', 1, 2), ('a_load', 3, 2), ('copy', 7, 0), ('b_keep', 9, 0), ('push', 12, 0))


def snapshot_register_cell():
    """沿用生产锁存逻辑，三个字段各占一层，反馈全走本地硬线。"""
    model = _bank_model(3, False)
    source = circuit_from_model(model)
    stencil = BusStencil((11, 13))
    clock = {name: model.inputs[name] for name, _, _ in _GATES}
    drivers = {}
    for node, gate in model.gates.items():
        data, select = gate.inputs
        if gate.kind != 'LogicGateIf' or not isinstance(data, Ref) or not isinstance(select, Ref):
            raise ValueError('叶端锁存的门型与固定模板不匹配')
        key = model.nets[Ref(node)], model.nets[select]
        if key in drivers:
            raise ValueError('叶端锁存的驱动与固定模板不匹配')
        drivers[key] = node, model.nets[data]
    recorded = set()
    for z in range(3):
        value, incoming = f'out_f{z}', f'f{z}'
        bus_a = model.outputs[value]
        _, bus_b = drivers[bus_a, clock['a_load']]
        a, b = ('a', z), ('b', z)

        def trace(net, *points):
            stencil.trace(net, *((x, y, z) for x, y in points))

        trace(a, (0, 0), (0, 7))
        trace(a, (0, 0), (4, 0), (4, 1))
        stencil.board.wire((4, 1, z), a, 2)
        for y in (1, 3):
            trace(a, (0, y), (2, y))
            stencil.board.wire((2, y, z), a, 0)
        trace(a, (0, 7), (2, 7))
        stencil.board.wire((2, 7, z), a, 0)
        stencil.pad(value, a, (0, 7, z), 2)
        trace(b, (6, 3), (6, 12))
        trace(b, (4, 3), (6, 3))
        stencil.board.wire((4, 3, z), b, 2)
        for y in (7, 9, 12):
            trace(b, (4, y), (6, y))
            stencil.board.wire((4, y, z), b, 2)
        trace(b, (6, 10), (2, 10), (2, 9))
        stencil.board.wire((2, 9, z), b, 0)
        trace(incoming, (0, 12), (2, 12))
        stencil.board.wire((2, 12, z), incoming, 0)
        stencil.pad(incoming, incoming, (0, 12, z), 2)
        for name, y, rotation in _GATES:
            net = bus_a if name in ('a_keep', 'a_load') else bus_b
            node, data_net = drivers[net, clock[name]]
            expected = bus_a if name in ('a_keep', 'copy') else model.inputs[incoming] if name == 'push' else bus_b
            if data_net != expected:
                raise ValueError(f'叶端锁存的 {name} 输入与固定模板不匹配')
            recorded.add(node)
            stencil.gate(source.circuit, source.nodes[node], (3, y, z), rotation)
            sign = 1 if rotation == 2 else -1
            y_in = y + sign
            trace(name, (3, y_in), (8, y_in))
            stencil.board.wire((3, y_in, z), name, 3 if sign == 1 else 1)
            if z < 2:
                stencil.board.wire((8, y_in, z), name, 0)
            if z > 0:
                stencil.board.wire((8, y_in, z), name, 1)
            if z == 2:
                trace(name, (8, y_in), (10, y_in))
                stencil.pad(name, name, (10, y_in, z), 0)
    for _, y, rotation in _GATES:
        row = y + (1 if rotation == 2 else -1)
        stencil.via(9, row, 0, 0)
        stencil.via(8, row+1, 1, 1)
    if recorded != model.gates.keys():
        raise ValueError('叶端锁存有未放置的门')
    return stencil.finish(source.circuit, source.inputs, source.outputs)
