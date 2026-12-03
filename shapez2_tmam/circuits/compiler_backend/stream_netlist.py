"""把生产布局的信号网还原为保留别名和反馈的原生 Circuit。"""

from collections import defaultdict
from dataclasses import dataclass

from ...mari.ports import PORTS
from ..circuit import Circuit, Gate, Literal, Ref, constant


@dataclass(frozen=True)
class NetlistCircuit:
    """元件的网表、公开端口及重编号表。"""

    circuit: Circuit
    inputs: dict[str, Ref]
    outputs: dict[str, Ref]
    nodes: dict[int, int]



def _net_of(model, ref, where: str) -> int:
    """取引用所属频道；网表缺项说明门和频道表不同源。"""
    net = model.nets.get(ref)
    if net is None:
        raise ValueError(f"{where} 引用的 {ref} 不在网表频道表里")
    return net


def _members(model, nodes, placeholder):
    """把频道展开为全部驱动引用；公开输入由占位引用补位。"""
    members = defaultdict(list)
    for ref, net in model.nets.items():
        node = nodes.get(ref.node)
        if node is not None:
            members[net].append(Ref(node, ref.port))
    for name, ref in placeholder.items():
        members[model.inputs[name]].append(ref)
    return {net: tuple(sorted(group, key=lambda ref: (ref.node, ref.port))) for net, group in members.items()}


def circuit_from_model(model) -> NetlistCircuit:
    """保留反馈闭环、同网全部驱动以及原生端口索引。"""
    gates = dict(model.gates)
    inputs = dict(model.inputs)
    nodes = {node: index for index, node in enumerate(sorted(gates))}
    start = len(gates)
    placeholder = {name: Ref(start + offset) for offset, name in enumerate(inputs)}
    claims = {}
    for name, net in inputs.items():
        if net in claims:
            raise ValueError(f"公开输入 {name} 与 {claims[net]} 共用频道 {net}")
        claims[net] = name

    members = _members(model, nodes, placeholder)
    representatives = {net: group[0] for net, group in members.items()}

    circuit = Circuit()
    for node in sorted(gates):
        gate = gates[node]
        ports = PORTS.get(gate.kind)
        if ports is None or gate.kind.startswith(('ControlledSignal', 'WireGlobal')):
            raise ValueError(f'建筑网格元件不支持 {gate.kind}')
        if len(gate.inputs) != len(ports[1]):
            raise ValueError(f'门 {node} 的输入数与原生端口表不一致')
        args = []
        for port, arg in enumerate(gate.inputs):
            if isinstance(arg, Literal):
                args.append(arg)
                continue
            if not isinstance(arg, Ref):
                raise ValueError(f"门 {node} 的输入 {port} 不是引用或常量：{arg!r}")
            net = _net_of(model, arg, f"门 {node} 的输入 {port}")
            if net not in representatives:
                raise ValueError(f"门 {node} 的输入 {port} 引用了没有驱动的频道 {net}")
            args.append(representatives[net])
        circuit.gates.append(Gate(gate.kind, tuple(args), gate.config))
    for offset in range(len(placeholder)):
        circuit.gates.append(Gate("ConstantSignal", (), constant(offset)))

    for net, group in sorted(members.items()):
        if len(group) > 1:
            circuit.aliases.append(group)

    outputs = {}
    for name, net in model.outputs.items():
        ref = representatives.get(net)
        if ref is None:
            raise ValueError(f"公开输出 {name} 没有驱动（频道 {net}）")
        outputs[name] = ref
    return NetlistCircuit(circuit, placeholder, outputs, nodes)
