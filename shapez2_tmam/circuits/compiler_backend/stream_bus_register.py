"""用五条跨层控制干线拼贴叶端 A/B 冻结寄存器。"""

from ..circuit import Ref
from .ported_leaf_snapshot import _bank_model
from .stream_bus import BusStencil
from .stream_netlist import circuit_from_model


_GATES = (('a_keep', 1, 2), ('a_load', 3, 2), ('copy', 7, 0), ('b_keep', 9, 0), ('push', 12, 0))
_PITCH = 5
_HEIGHT = 13


def _drivers(model):
    drivers = {}
    for node, gate in model.gates.items():
        data, select = gate.inputs
        if gate.kind != 'LogicGateIf' or not isinstance(data, Ref) or not isinstance(select, Ref):
            raise ValueError('叶端锁存的门型与固定模板不匹配')
        key = model.nets[Ref(node)], model.nets[select]
        if key in drivers:
            raise ValueError('叶端锁存的驱动与固定模板不匹配')
        drivers[key] = node, model.nets[data]
    return drivers


def _field(stencil, name, x, z, east):
    """每个字段的两条回授线留在同一层，数据口与控制干线分边。"""
    a, b = ('a', name), ('b', name)

    def trace(net, *points):
        stencil.trace(net, *((x + dx, y, z) for dx, y in points))

    def end(net, dx, y, side):
        stencil.board.wire((x + dx, y, z), net, side)

    trace(a, (0, 0), (0, 7))
    trace(a, (0, 0), (3, 0), (3, 1))
    end(a, 3, 1, 2)
    for y in (1, 3, 7):
        trace(a, (0, y), (1, y))
        end(a, 1, y, 0)
    stencil.pad(f'out_{name}', a, (x, 0, z), 3)

    trace(b, (4, 3), (4, 12))
    for y in (3, 7, 9, 12):
        trace(b, (3, y), (4, y))
        end(b, 3, y, 2)
    trace(b, (4, 10), (1, 10), (1, 9))
    end(b, 1, 9, 0)
    trace(name, (0, 12), (1, 12))
    end(name, 1, 12, 0)
    if east:
        right = stencil.size[0] - 1
        stencil.trace(name, (x, 12, z), (x, 13, z), (right, 13, z))
        stencil.pad(name, name, (right, 13, z), 0)
    else:
        stencil.pad(name, name, (x, 12, z), 1)


def snapshot_register_cell(fields=15, *, east_inputs=(), separate_commit=None):
    """拼贴字段阵。若最高层仅有一个字段，可以独立引出该字段的写入控制。"""
    if fields != 1 and fields not in range(3, 28):
        raise ValueError('锁存阵需要一个字段，或三至二十七个字段')
    if separate_commit is not None and (separate_commit != 2 or fields not in (3, 4, 5)):
        raise ValueError('独立写入控制需要最高层只有 f2')
    if any(index not in range(fields) for index in east_inputs):
        raise ValueError('锁存阵输入编号越界')
    if len({index % 3 for index in east_inputs}) != len(east_inputs):
        raise ValueError('锁存阵东边每个建筑层只能引出一个数据入口')
    model = _bank_model(fields, False, separate_commit=separate_commit)
    source = circuit_from_model(model)
    edge = _PITCH * ((fields + 2) // 3)
    stencil = BusStencil((edge + 4, _HEIGHT + bool(east_inputs)))
    split = {'copy': 'field_copy', 'push': 'field_push'} if separate_commit is not None else {}
    clock = {name: model.inputs[name] for name in (*(n for n, _, _ in _GATES), *split.values())}
    drivers = _drivers(model)
    recorded = set()
    for field in range(fields):
        group, z = divmod(field, 3)
        x = group * _PITCH
        name = f'f{field}'
        bus_a = model.outputs[f'out_{name}']
        _, bus_b = drivers[bus_a, clock['a_load']]
        a_branch = {'a_keep': bus_a, 'a_load': bus_b}
        b_branch = {'copy': bus_a, 'b_keep': bus_b, 'push': model.inputs[name]}
        _field(stencil, name, x, z, field in east_inputs)
        for control, y, rotation in _GATES:
            branches = a_branch if control in a_branch else b_branch
            net = bus_a if branches is a_branch else bus_b
            line = split.get(control, control) if field == separate_commit else control
            node, data_net = drivers[net, clock[line]]
            if data_net != branches[control]:
                raise ValueError(f'叶端锁存的 {control} 输入与固定模板不匹配')
            recorded.add(node)
            stencil.gate(source.circuit, source.nodes[node], (x + 2, y, z), rotation)
            sign = 1 if rotation == 2 else -1
            stencil.board.wire((x + 2, y + sign, z), line, 3 if sign == 1 else 1)
    for control, y, rotation in _GATES:
        row = y + (1 if rotation == 2 else -1)
        if fields == 1:
            stencil.trace(control, (2, row, 0), (edge + 3, row, 0))
            stencil.pad(control, control, (edge + 3, row, 0), 0)
            continue
        if control in split:
            for z in (0, 1):
                stencil.trace(control, (2, row, z), (edge + 1, row, z))
            stencil.trace(split[control], (2, row, 2), (edge + 3, row, 2))
            stencil.board.wire((edge + 1, row, 0), control, 0)
            stencil.board.wire((edge + 1, row, 1), control, 0)
            stencil.via(edge + 2, row, 0, 0)
            stencil.trace(control, (edge + 1, row, 1), (edge + 1, row + 1, 1), (edge + 3, row + 1, 1))
            stencil.pad(control, control, (edge + 3, row + 1, 1), 0)
            stencil.pad(split[control], split[control], (edge + 3, row, 2), 0)
            continue
        for z in range(3):
            stencil.trace(control, (2, row, z), (edge + 1, row, z))
        for z in (0, 1):
            stencil.board.wire((edge + 1, row, z), control, 0)
        for z in (1, 2):
            stencil.board.wire((edge + 1, row, z), control, 1)
        stencil.via(edge + 2, row, 0, 0)
        stencil.via(edge + 1, row + 1, 1, 1)
        stencil.trace(control, (edge + 1, row, 2), (edge + 3, row, 2))
        stencil.pad(control, control, (edge + 3, row, 2), 0)
    if recorded != model.gates.keys():
        raise ValueError('叶端锁存有未放置的门')
    feedback = {}
    for field in range(fields):
        group, level = divmod(field, 3)
        x = group * _PITCH
        feedback[f'a_f{field}'] = (x, 0, level)
        feedback[f'b_f{field}'] = (x + 4, 3, level)
    return stencil.finish(source.circuit, source.inputs, source.outputs, feedback=feedback)
