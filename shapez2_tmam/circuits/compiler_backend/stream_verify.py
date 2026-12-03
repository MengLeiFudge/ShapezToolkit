"""整厂原生接线的精确静态等价证明；只读蓝图几何，不模拟门、不推进时钟。

导线分量由 `Wiring` 按原生端口几何求出，校对逐项比对：别名组内的全部提供者、
原始输出端口索引、常量编码、公开端口朝向、短距配对和未登记建筑。反馈环保持
图结构，不排拓扑序，因此环网与普通网表用同一套判据。
"""

from collections.abc import Mapping, Sequence

from ...mari.blueprint import DIRECTIONS, Wiring, _kind
from ...mari.ports import PORTS
from ..circuit import Literal, Ref, constant
from ..compact_audit import _board, _dead_wires, _short_links
from ..foundations import platform_ground, platform_interior
from ._signal_graph import strong_components
from .ported_assembly import require_public_access
from .ported_layout import _local_sources

_RX = "WireTransmitterReceiver"
_TX = "WireTransmitterSender"
_CONSTANT = "ConstantSignal"
_MAX_REPORTED = 20


def _sites(report) -> dict[int, tuple[int, int, int, int]]:
    """读出每个门 id 的物理坐标；序列里的 None 表示外部入口占位。"""
    nodes = report.get("nodes") or ()
    items = nodes.items() if isinstance(nodes, Mapping) else enumerate(nodes)
    sites = {}
    for node, site in items:
        if site is None:
            continue
        board, x, y, level = site
        sites[int(node)] = (int(board), int(x), int(y), int(level))
    return sites


def _pin_site(value) -> tuple[int, dict]:
    """读出公开端口的板号与原生命名字段；单板报告可省略板号。"""
    if not isinstance(value, Mapping) and isinstance(value, Sequence) and len(value) == 2:
        board, pin = value
        return int(board), pin
    return 0, value


def _pins(report, key: str) -> dict[str, tuple[int, dict]]:
    """读出 `report` 里的公开端口表，缺失即拒绝。"""
    table = report.get(key)
    if not isinstance(table, Mapping):
        raise ValueError(f"报告缺少 {key} 端口表")
    return {name: _pin_site(value) for name, value in table.items()}


def _absolute(wiring, index: int) -> tuple[int, int, int, int]:
    board, x, y, z = wiring.sites[index]
    platform = wiring.platforms[board]
    return (x + 20 * platform.get('X', 0), y + 20 * platform.get('Y', 0), z + 20 * platform.get('Z', 0),
            wiring.entries[index][1].get('R', 0))


def _is_wire(kind: str) -> bool:
    """判断纯导线建筑：只有导线接点、没有逻辑出入口。"""
    outputs, inputs, wires = PORTS.get(kind, ((), (), ()))
    return not outputs and not inputs and bool(wires)


def _pin_entry(wiring, name, value, kind, side, problems) -> int | None:
    """核对公开端口的建筑类型与朝向，返回导线索引。"""
    board, pin = value
    site = (board, pin.get("X", 0), pin.get("Y", 0), pin.get("L", 0))
    index = wiring.lookup.get(site)
    if index is None:
        problems.append(f"{side} {name} 的端口 {site} 没有建筑")
        return None
    entry = wiring.entries[index][1]
    actual = _kind(entry)
    if actual != kind:
        problems.append(f"{side} {name} 的端口 {site} 是 {actual} 而不是 {kind}")
    if entry.get("R", 0) != pin.get("R", 0):
        problems.append(f"{side} {name} 的端口 {site} 朝向 {entry.get('R', 0)} 与报告 {pin.get('R', 0)} 不一致")
    platform = wiring.platforms[board]
    shape = platform['T'], platform.get('R', 0)
    x, y = site[1:3]
    inward = (entry.get('R', 0) + (2 if kind == _TX else 0)) % 4
    dx, dy = DIRECTIONS[inward]
    interior = platform_interior(*shape)
    if (x, y) not in platform_ground(*shape) - interior or (x + dx, y + dy) not in interior:
        problems.append(f'{side} {name} 没有朝外安装在原生凹口')
    return index


def _alias_groups(circuit, problems) -> dict[Ref, tuple[Ref, ...]]:
    """展开别名组；组内重复或跨组重叠都不可静态证明。"""
    groups: dict[Ref, tuple[Ref, ...]] = {}
    for group in circuit.aliases:
        members = tuple(group)
        if not members or len(set(members)) != len(members):
            problems.append(f"别名组 {members} 为空或含重复引用")
            continue
        for ref in members:
            if ref in groups:
                problems.append(f"别名引用 {ref} 出现在多个组")
            groups[ref] = members
    return groups


def _check_ref(circuit, ref, problems, where: str) -> None:
    """核对引用落在现有门的原生输出端口内。"""
    if not isinstance(ref, Ref):
        problems.append(f"{where} 不是 Ref：{ref!r}")
        return
    if not 0 <= ref.node < len(circuit.gates):
        problems.append(f"{where} 引用了不存在的门 {ref.node}")
        return
    outputs = len(PORTS[circuit.gates[ref.node].kind][0])
    if not 0 <= ref.port < outputs:
        problems.append(f"{where} 的端口 {ref.port} 超出 {circuit.gates[ref.node].kind} 的 {outputs} 个出口")


def feedback_links(wiring):
    """从原生驱动和飞线中恢复反馈，紧凑环按 512 节点界定。"""
    graph = {i: {parent for p in range(len(wiring.pins[i][1])) for parent, _ in wiring._direct_sources(i, p)}
             for i, (_, entry) in enumerate(wiring.entries) if not _is_wire(_kind(entry))}
    for receiver, sender in wiring.short_ports.items():
        graph[receiver].add(sender)
    cyclic = [group for group in strong_components(graph) if len(group) > 1 or group[0] in graph[group[0]]]
    compact = {i: group[0] for group in cyclic if len(group) <= 512 for i in group}
    return len(cyclic), sum(receiver in compact and compact[receiver] == compact.get(sender)
                            and wiring.sites[receiver][0] == wiring.sites[sender][0]
                            for receiver, sender in wiring.short_ports.items())


def verify(circuit, blueprint, report, *, inputs, outputs) -> dict:
    """证明蓝图与网表逐端口等价，返回校对计数。

    `report['nodes']` 给出每个门 id 的 `(board, x, y, level)`，外部入口占位可为 None；
    `report['inputs']` / `report['outputs']` 给出公开端口的 `(board, 原生建筑字段)`。
    别名组视为同一频道，期望提供者是组内全部输出；不一致时汇总抛出 `ValueError`。
    """
    island = (blueprint.get("BP") or blueprint) if isinstance(blueprint, Mapping) else blueprint
    wiring = Wiring(island)
    sites = _sites(report)
    in_pins = _pins(report, "inputs")
    out_pins = _pins(report, "outputs")
    problems: list[str] = []

    if set(inputs) != set(in_pins):
        problems.append(f"公开输入与报告不一致：{sorted(set(inputs) ^ set(in_pins))}")
    if set(outputs) != set(out_pins):
        problems.append(f"公开输出与报告不一致：{sorted(set(outputs) ^ set(out_pins))}")

    in_index = {name: _pin_entry(wiring, name, in_pins[name], _RX, "输入", problems)
                for name in set(inputs) & set(in_pins)}
    out_index = {name: _pin_entry(wiring, name, out_pins[name], _TX, "输出", problems)
                 for name in set(outputs) & set(out_pins)}

    placed: dict[int, int] = {}
    for node, site in sites.items():
        if not 0 <= node < len(circuit.gates):
            problems.append(f'报告登记了不存在的门 {node}')
            continue
        index = wiring.lookup.get(site)
        if index is None:
            problems.append(f"门 {node} 的位置 {site} 没有建筑")
            continue
        placed[node] = index
    if len(set(placed.values())) != len(placed):
        problems.append('多个门重复占用同一建筑位置')

    external: dict[int, int] = {}
    for name, ref in inputs.items():
        if not isinstance(ref, Ref) or ref.port != 0 or not 0 <= ref.node < len(circuit.gates):
            raise ValueError(f"公开输入 {name} 必须是 Ref(node, 0) 占位")
        index = in_index.get(name)
        if index is None:
            continue
        if external.setdefault(ref.node, index) != index:
            raise ValueError(f"外部占位 {ref.node} 同时对应多个入口")

    for node, index in placed.items():
        if node in external and external[node] != index:
            problems.append(f"外部占位 {node} 的物理位置 {wiring.sites[index]} 不是其入口")

    retained = getattr(circuit, "retained_nodes", None)
    required = set(range(len(circuit.gates))) if retained is None else set(retained)
    required -= set(external)
    for node in sorted(required - set(placed)):
        problems.append(f"门 {node} 缺少物理位置")
    for node in sorted(set(placed) & (set(range(len(circuit.gates))) - required - set(external))):
        problems.append(f"门 {node} 已被导出裁剪却仍在蓝图里")

    groups = _alias_groups(circuit, problems)
    used_literals = set()

    for node, gate in enumerate(circuit.gates):
        for port, arg in enumerate(gate.inputs):
            if isinstance(arg, Ref):
                _check_ref(circuit, arg, problems, f"门 {node} 的输入 {port}")
    for group in circuit.aliases:
        for ref in group:
            _check_ref(circuit, ref, problems, "别名成员")
    for name, ref in outputs.items():
        _check_ref(circuit, ref, problems, f"公开输出 {name}")

    resolved: dict[Ref, frozenset | None] = {}

    def provider(ref: Ref) -> tuple[int, int] | None:
        if ref.node in external:
            if ref.port:
                problems.append(f"外部占位 {ref.node} 只有输出 0，被引用为端口 {ref.port}")
            return external[ref.node], 0
        index = placed.get(ref.node)
        if index is None:
            return None
        return index, ref.port

    def expected(ref: Ref) -> frozenset | None:
        """别名组内全部提供者的物理引用集合。"""
        if ref in resolved:
            return resolved[ref]
        members = groups.get(ref, (ref,))
        values = [provider(member) for member in members]
        resolved[ref] = None if any(value is None for value in values) else frozenset(values)
        return resolved[ref]

    checked_ports = 0
    literal_ports = 0
    for node, index in sorted(placed.items()):
        if node in external:
            # 外部入口占位可直接落在板缝端口上，入口类型由上方的方向核对负责。
            continue
        entry = wiring.entries[index][1]
        site = wiring.sites[index]
        gate = circuit.gates[node]
        kind = _kind(entry)
        if kind != gate.kind:
            problems.append(f"门 {node} 位置 {site} 是 {kind} 而不是 {gate.kind}")
            continue
        if entry.get("C") != gate.config:
            problems.append(f"门 {node} 位置 {site} 的配置 {entry.get('C')!r} 与网表 {gate.config!r} 不一致")
        ports = PORTS[gate.kind][1]
        if len(gate.inputs) != len(ports):
            problems.append(f"门 {node} 的 {len(gate.inputs)} 个输入与原生 {len(ports)} 个入口不一致")
            continue
        for port, arg in enumerate(gate.inputs):
            checked_ports += 1
            actual = _local_sources(wiring, index, port)
            if isinstance(arg, Literal):
                literal_ports += 1
                if arg.value is None and not actual:
                    continue
                want = constant(arg.value)
                exact = len(actual) == 1 and all(
                    _kind(wiring.entries[i][1]) == _CONSTANT and wiring.entries[i][1].get("C") == want
                    for i, _ in actual)
                if exact:
                    used_literals.update(i for i, _ in actual)
                else:
                    problems.append(f"门 {node} 位置 {site}/{port} 的常量 {actual} 不等于 {want}")
            elif isinstance(arg, Ref):
                want = expected(arg)
                if want is None or set(actual) != want:
                    problems.append(f'门 {node} 位置 {site}/{port} 的驱动 {actual} 与网表引用 {arg} 不一致')
            else:
                problems.append(f"门 {node} 的输入 {port} 既不是 Ref 也不是 Literal：{arg!r}")

    for name, ref in outputs.items():
        index = out_index.get(name)
        if not isinstance(ref, Ref):
            problems.append(f"公开输出 {name} 不是 Ref：{ref!r}")
            continue
        if index is None:
            continue
        want = expected(ref)
        actual = _local_sources(wiring, index, 0)
        if want is None or set(actual) != want:
            problems.append(f'输出 {name} 位置 {wiring.sites[index]} 的驱动 {actual} 与网表引用 {ref} 不一致')

    open_pins = {i for i in (*in_index.values(), *out_index.values()) if i is not None}
    paired = set(wiring.short_ports) | set(wiring.short_ports.values())
    for index in sorted(open_pins & paired):
        problems.append(f"公开端口 {wiring.sites[index]} 同时参与板内短距配对")

    if len(open_pins) != len(inputs) + len(outputs):
        problems.append('公开端口缺失或复用同一建筑')
    used = set(placed.values()) | open_pins | paired | used_literals
    aux_constants = len(used_literals - set(placed.values()))
    for index, (_, entry) in enumerate(wiring.entries):
        if index in used:
            continue
        kind = _kind(entry)
        if _is_wire(kind):
            continue
        problems.append(f"存在未登记建筑：{kind}，{wiring.sites[index]}")

    rows = [_board(i, board, board['B']['Entries']) for i, board in enumerate(wiring.platforms)]
    islands = set()
    for row in rows:
        if row['errors'] or row['unknown'] or row['duplicated'] or not islands.isdisjoint(row['island_cells']):
            problems.append(f"平台 {row['platform']} 有几何错误、未知器件或重叠")
        islands.update(row['island_cells'])
    counts, links = _short_links(rows, {_absolute(wiring, i) for i in open_pins})
    invalid_pairs = ('unpaired', 'ambiguous', 'fanout', 'public_paired')
    if any(counts[key] for key in invalid_pairs) or len(links) != len(wiring.short_ports):
        problems.append(f'短距端口无法证明唯一配对：{dict(counts)}')
    if any(not link['adjacent'] for link in links):
        problems.append('跨板飞线需要在同岛层相邻平台的相向凹口相隔 5 格')
    require_public_access(wiring)
    feedback, compact_jumps = feedback_links(wiring)
    if compact_jumps:
        problems.append(f'紧凑反馈环含 {compact_jumps} 对板内飞线')

    if problems:
        detail = "\n".join(problems[:_MAX_REPORTED])
        more = "" if len(problems) <= _MAX_REPORTED else f"\n另有 {len(problems) - _MAX_REPORTED} 处不一致"
        raise ValueError(f"原生接线与网表不等价（{len(problems)} 处）：\n{detail}{more}")

    return {
        "ok": True,
        "circuit_gates": len(required),
        "mapped_gates": len(placed),
        "aux_constants": aux_constants,
        "inputs": len(inputs),
        "outputs": len(outputs),
        "checked_ports": checked_ports,
        "literal_ports": literal_ports,
        "aliases": len(circuit.aliases),
        "short_pairs": len(wiring.short_ports),
        'seam_pairs': sum(link['from'] != link['to'] for link in links),
        'feedback_components': feedback,
        'compact_feedback_jumps': compact_jumps,
        'entries': len(wiring.entries),
        'unloaded_wire_entries': _dead_wires(wiring),
        "platforms": len(wiring.platforms),
    }
