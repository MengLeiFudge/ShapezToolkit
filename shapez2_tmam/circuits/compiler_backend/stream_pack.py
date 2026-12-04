"""Compile reusable building-grid cells and tile them inside native large platforms."""

from collections import defaultdict
from dataclasses import dataclass, field, replace
from itertools import product

from ...mari.blueprint import DIRECTIONS, _kind
from ...mari.ports import PORTS
from ..circuit import Circuit, Gate, Ref, constant
from ..compact_audit import _footprint
from ..foundations import FOUNDATION_CHUNKS, TILE_SIZE, foundation_origin, foundation_tiles, platform_ground, platform_interior
from ._snapshot_router import _join
from .ported_layout import Notch, _Netlist, _RoutingBoard, _edge, _layout, _open_notches
from .stream_verify import verify
from .stream_netlist import circuit_from_model

_FOUNDATIONS = ('Foundation_3x3', 'Foundation_2x4', 'Foundation_2x3', 'Foundation_2x2')


@dataclass(frozen=True)
class Cell:
    """An already routed rectangle. Its boundary pads are ordinary wire ends."""

    circuit: Circuit
    size: tuple[int, int]
    entries: tuple[dict, ...]
    nodes: dict[int, tuple[int, int, int]]
    inputs: dict[str, Ref]
    outputs: dict[str, Ref]
    pads: dict[str, tuple[int, int, int, int]]
    feedback: dict[str, tuple[int, int, int]] = field(default_factory=dict)


def turn_cell(cell):
    """将建筑平面内均为单格的切片转向对边，保持建筑层不变。"""
    width, height = cell.size

    def turn(x, y, z):
        return width - x - 1, height - y - 1, z

    return replace(cell,
                   entries=tuple(dict(e, X=width - e['X'] - 1, Y=height - e['Y'] - 1, R=(e['R'] + 2) % 4)
                                 for e in cell.entries),
                   nodes={n: turn(*point) for n, point in cell.nodes.items()},
                   pads={name: (*turn(x, y, z), (direction + 2) % 4)
                         for name, (x, y, z, direction) in cell.pads.items()},
                   feedback={name: turn(*point) for name, point in cell.feedback.items()})


@dataclass(frozen=True)
class Instance:
    name: str
    cell: Cell
    inputs: dict[str, str]


@dataclass(frozen=True)
class Assembly:
    document: dict
    report: dict
    circuit: Circuit
    inputs: dict[str, Ref]
    outputs: dict[str, Ref]

    def verify(self, document, report):
        """以同一来源网表核对内存蓝图或重新解码的导出件。"""
        return verify(self.circuit, document, report, inputs=self.inputs, outputs=self.outputs)


def _model(circuit, inputs, outputs):
    model = object.__new__(_Netlist)
    model.nets = circuit.channel_map()
    external = {ref.node for ref in inputs.values()}
    retained = circuit.retained_nodes
    live = range(len(circuit.gates)) if retained is None else sorted(retained)
    model.gates = {n: circuit.gates[n] for n in live if n not in external}
    model.inputs = {name: model.nets[ref] for name, ref in inputs.items()}
    model.outputs = {name: model.nets[ref] for name, ref in outputs.items()}
    model.methods = dict.fromkeys(outputs, '建筑网格元件')
    model.writers, model.readers = defaultdict(set), defaultdict(list)
    for n, gate in model.gates.items():
        for p in range(len(PORTS[gate.kind][0])):
            model.writers[model.nets[Ref(n, p)]].add(n)
        for arg in gate.inputs:
            if isinstance(arg, Ref):
                model.readers[model.nets[arg]].append(n)
    model.live = set(model.readers) | set(model.outputs.values())
    model.lane_nets = tuple(model.outputs.values())
    return model


def compile_cell(circuit, inputs, outputs, *, size, facing=None, feedback_safe=False):
    """Route one functional netlist in a building rectangle without a foundation.

    Inputs face west and outputs east. Port positions may be fixed as (row, level)
    to align a bus. An optional third item selects the face and makes row the edge axis.
    Use feedback_safe for a slice whose input and output will share a feedback loop.
    """
    if len(set(inputs.values())) != len(inputs):
        raise ValueError('元件需要唯一的公开输入引用')
    model = _model(circuit, inputs, outputs)
    if feedback_safe:
        model.feedback_nets = frozenset(model.live)
    return _compile_model_cell(model, circuit, inputs, outputs, size, facing)


def compile_model_cell(model, *, size, facing=None):
    """精排生产组合或反馈元件，反馈网沿用原模型的布局与禁飞线约束。"""
    source = circuit_from_model(model)
    return _compile_model_cell(model, source.circuit, source.inputs, source.outputs, size, facing, source.nodes)


def _compile_model_cell(model, circuit, inputs, outputs, size, facing, nodes=None):
    if not outputs or set(inputs) & set(outputs):
        raise ValueError('元件需要唯一的公开端口及至少一个输出')
    w, h = size
    if w < 5 or h < 3:
        raise ValueError('元件矩形小于端口和门的可用范围')
    facing = {} if facing is None else facing
    if facing.keys() - (inputs.keys() | outputs.keys()):
        raise ValueError('未知的元件边界端口')
    if any(gate.kind.startswith('ControlledSignal') for gate in model.gates.values()):
        raise ValueError('网格元件只接受本地器件')

    def ports(names, side):
        positions = {}
        for name in names:
            if name in facing:
                axis, level, *normal = facing[name]
                face = side if not normal else normal[0]
                if face not in ('E', 'S', 'W', 'N') or len(normal) > 1:
                    raise ValueError('未知的元件端口朝向')
                axis_limit = h if face in ('E', 'W') else w
                if not (0 <= axis < axis_limit and 0 <= level < 3):
                    raise ValueError('元件边缘端口越界')
                positions[name] = axis, level, face
        if len(set(positions.values())) != len(positions):
            raise ValueError('元件边缘端口冲突')
        free = ((y, z, side) for y, z in product(range(1, h - 1), range(3))
                if (y, z, side) not in positions.values())
        for name in names:
            if name not in positions:
                position = next(free, None)
                if position is None:
                    raise ValueError(f'元件 {side} 边容量不足')
                positions[name] = position
        result = {}
        for name, (axis, level, face) in positions.items():
            x, y = {'E': (w, axis), 'S': (axis, h), 'W': (-1, axis), 'N': (axis, -1)}[face]
            result[name] = Notch(x, y, level, face)
        return result

    iports, oports = ports(inputs, 'W'), ports(outputs, 'E')
    if set(iports.values()) & set(oports.values()):
        raise ValueError('元件入口与出口重叠')
    lanes = tuple((min(h - 1, max(0, p.y)), p.level) for p in oports.values())
    if len(lanes) < len(model.lane_nets):
        lanes = tuple((1 + i % (h - 2), i // (h - 2)) for i in range(len(model.lane_nets)))
    units = model.feedback_units or model.units()
    bp, report = _layout(model, units, _FOUNDATIONS[0], 0, 2, lanes, iports, oports,
                         front=2, route_budget=240, rectangle=size)
    coordinates = report['coordinates']
    if nodes is not None:
        coordinates = {nodes[node]: position for node, position in coordinates.items()}
    all_ports = iports | oports
    pins = {(p.x, p.y, p.level) for p in all_ports.values()}
    pads = {}
    for name, point in all_ports.items():
        side = 'ESWN'.index(point.side)
        dx, dy = DIRECTIONS[side]
        pads[name] = point.x - dx, point.y - dy, point.level, side
    entries = bp['BP']['Entries'][0]['B']['Entries']
    return Cell(circuit, size, tuple(e for e in entries if (e['X'], e['Y'], e['L']) not in pins),
                coordinates, dict(inputs), dict(outputs), pads)


def _place_instances(rows, board, row_pitch, margin, column_gap):
    page, y = 0, margin
    for row in rows:
        height = max(i.cell.size[1] for i in row)
        width = sum(i.cell.size[0] for i in row) + (len(row) - 1) * column_gap
        if width + 2 * margin > board.width or height + 2 * margin > board.height:
            raise ValueError('元件行超出大平台的建筑网格')
        if y + height + margin > board.height:
            page, y = page + 1, margin
        x = margin
        for instance in row:
            yield instance, page, x, y
            x += instance.cell.size[0] + column_gap
        y += max(height + 2, row_pitch)


def _expand(placements, inputs, outputs):
    """Compose copies of the logical templates, retaining their exact gate identities."""
    circuit = Circuit()
    external = {name: circuit.add('ConstantSignal', config=constant(i)) for i, name in enumerate(inputs)}
    values: dict[str, Ref | str] = {**external}
    copies = []
    for instance, page, x, y in placements:
        cell = instance.cell
        if instance.inputs.keys() != cell.inputs.keys():
            raise ValueError(f'{instance.name} 的元件输入不齐')
        mapping = {ref.node: instance.inputs[name] for name, ref in cell.inputs.items()}
        for n in cell.nodes:
            mapping[n] = Ref(len(circuit.gates))
            circuit.gates.append(cell.circuit.gates[n])
        for name, ref in cell.outputs.items():
            out = f'{instance.name}.{name}'
            if out in values:
                raise ValueError(f'信号名重复 {out}')
            own = mapping[ref.node]
            values[out] = own if isinstance(own, str) else Ref(own.node, ref.port)
        copies.append((cell, mapping, page, x, y))
    def resolve(name):
        seen = set()
        while name not in seen:
            seen.add(name)
            value = values.get(name)
            if isinstance(value, Ref):
                return value
            if value is None:
                raise ValueError(f'信号 {name} 没有来源')
            name = value
        raise ValueError(f'信号 {name} 在没有驱动的转接口中循环')

    locations = {}
    for cell, mapping, page, x, y in copies:
        def translate(ref):
            local = mapping[ref.node]
            if isinstance(local, str):
                return resolve(local)
            return Ref(local.node, ref.port)
        for n, (dx, dy, dz) in cell.nodes.items():
            gate = cell.circuit.gates[n]
            dest = translate(Ref(n)).node
            circuit.gates[dest] = Gate(gate.kind, tuple(translate(r) if isinstance(r, Ref) else r for r in gate.inputs),
                                       gate.config)
            locations[dest] = page, dx + x, dy + y, dz
        circuit.aliases.extend(tuple(map(translate, group)) for group in cell.circuit.aliases)
    return circuit, external, {name: resolve(net) for name, net in outputs.items()}, locations


def _pin_report(notch, receive):
    return dict(X=notch.x, Y=notch.y, L=notch.level, R=notch.rotation(receive))


def _packing_board(foundation, route_budget=1200):
    if foundation not in _FOUNDATIONS:
        raise ValueError(f'网格拼贴只支持大平台：{foundation}')
    board = _RoutingBoard(foundation=foundation)
    board.ground = platform_interior(foundation)
    board.route_budget = route_budget
    return board


def assemble(rows, *, inputs, outputs, foundation='Foundation_3x3', row_pitch=0, margin=1, column_gap=1):
    """Tile rows on consecutive adjacent large platforms and verify native drivers.

    Instance signals are named ``instance.output``. Between cells only their exposed
    pads participate in routing. There are no automatically inserted relay platforms.
    """
    if not rows or any(not row for row in rows):
        raise ValueError('至少需要一行元件，元件行不能为空')
    if min(margin, column_gap) < 1:
        raise ValueError('平台边缘和相邻元件间至少留一格用于接线')
    positions = _place_instances(rows, _packing_board(foundation), row_pitch, margin, column_gap)
    return assemble_placed(positions, inputs=inputs, outputs=outputs, foundation=foundation)


def _island_layout(islands, total):
    if len(islands) != total:
        raise ValueError('每块平台需要基础类型和左上岛格坐标')
    kinds, origins, occupied = [], [], {}
    for page, (kind, x, y) in enumerate(islands):
        if kind not in _FOUNDATIONS or type(x) is not int or type(y) is not int:
            raise ValueError(f'无效的大平台基础类型或岛格坐标：{kind, x, y}')
        kinds.append(kind)
        dx, dy = foundation_origin(kind)
        origins.append((x - dx, y - dy))
        for tx, ty in foundation_tiles(kind):
            point = x + tx, y + ty
            if point in occupied:
                raise ValueError(f'大平台岛格重叠：{point}')
            occupied[point] = page
    return kinds, origins, occupied


def assemble_placed(positions, *, inputs, outputs, foundation='Foundation_3x3', backfill=False, public_levels=None,
                    defer=(), seam_lanes=None, seam_axis='X', grid=None, public_sides=None, route_first=(),
                    route_budget=1200, public_lanes=None, islands=None):
    """按 (元件, 平台序号, x, y) 拼贴，使相向元件端口共用同格短接。

    grid 按平台序号给出 (gx, gy)，单位为整块平台。省略时沿 seam_axis 排成单行。
    islands 改用 (基础类型, 左上岛格 X, 左上岛格 Y)，可混排尺寸。两种定位方式互斥。
    seam_lanes 以信号名或 (信号名, 发送平台, 接收平台) 固定沿边坐标和建筑层。
    backfill 允许借用元件矩形空格，public_levels 固定公开凹口的建筑层。
    public_lanes 固定对接现成蓝图的公开凹口，沿边坐标与 seam_lanes 同口径。
    route_first 优先接指定信号，也可用 (信号名, 平台序号) 只调整其中一板。defer 延后普通信号。
    """
    positions = tuple(positions)
    public_levels = {} if public_levels is None else public_levels
    public_sides = {} if public_sides is None else public_sides
    public_lanes = {} if public_lanes is None else public_lanes
    deferred = set(defer)
    first = {name: i for i, name in enumerate(route_first)}
    seam_lanes = {} if seam_lanes is None else seam_lanes
    if seam_axis not in ('X', 'Y'):
        raise ValueError('拼贴板缝轴须为 X 或 Y')
    if public_levels.keys() - (set(inputs) | outputs.keys()) or any(z not in range(3) for z in public_levels.values()):
        raise ValueError('公开凹口使用了未知信号或建筑层')
    if public_lanes.keys() - (set(inputs) | outputs.keys()):
        raise ValueError('公开凹口坐标使用了未知信号')
    pages = {page for _, page, _, _ in positions}
    total = len(pages)
    if not positions or pages != set(range(total)):
        raise ValueError('元件平台须从零连续编号')
    if islands is not None and grid is not None:
        raise ValueError('grid 与 islands 只能使用一种平台定位方式')
    if grid is None:
        grid = tuple((page, 0) if seam_axis == 'X' else (0, page) for page in range(total))
    else:
        grid = tuple(tuple(point) for point in grid)
        if len(grid) != total or any(len(point) != 2 or any(type(v) is not int for v in point) for point in grid):
            raise ValueError('每块平台需要一个整点网格坐标 (gx, gy)')
    page_at = {point: page for page, point in enumerate(grid)}
    if len(page_at) != total:
        raise ValueError('两块平台不能使用同一个网格坐标')
    neighbors = [{page_at[x + dx, y + dy]: side for side, (dx, dy) in zip('ESWN', DIRECTIONS, strict=True)
                  if (x + dx, y + dy) in page_at} for x, y in grid]
    if len(set(inputs)) != len(inputs):
        raise ValueError('公开输入名重复')
    if islands is None:
        if foundation not in _FOUNDATIONS:
            raise ValueError(f'网格拼贴只支持大平台：{foundation}')
        width, height = FOUNDATION_CHUNKS[foundation]
        kinds = [foundation] * total
        origins = [(gx * width, gy * height) for gx, gy in grid]
        island_at = {}
    else:
        kinds, origins, island_at = _island_layout(tuple(islands), total)
    boards = [_packing_board(kind, route_budget) for kind in kinds]
    circuit, external, exports, locations = _expand(positions, inputs, outputs)
    grounds = [platform_ground(kind) for kind in kinds]
    notches = [list(_open_notches(ground, board.ground)) for ground, board in zip(grounds, boards, strict=True)]
    drivers = {}
    demand = defaultdict(set)
    pins = defaultdict(lambda: defaultdict(set))
    interfaces = {'inputs': {}, 'outputs': {}}
    rectangles = [set() if backfill else board.occupied for board in boards]
    for instance, page, x, y in positions:
        cell, board = instance.cell, boards[page]
        w, h = cell.size
        if min(x, y) < 1 or x + w >= board.width or y + h >= board.height:
            raise ValueError(f'元件 {instance.name} 越出平台内部接线区')
        footprint = set(product(range(x, x + w), range(y, y + h), range(3)))
        if not rectangles[page].isdisjoint(footprint):
            raise ValueError(f'元件 {instance.name} 的拼贴矩形重叠')
        rectangles[page].update(footprint)
        if backfill:
            for entry in cell.entries:
                occupied = _footprint(entry, _kind(entry))
                if occupied is None:
                    raise ValueError(f'元件 {instance.name} 含未知占格的建筑')
                translated = {(x + dx, y + dy, z) for dx, dy, z in occupied}
                if not translated <= footprint or not board.occupied.isdisjoint(translated):
                    raise ValueError(f'元件 {instance.name} 的建筑越界或重叠')
                board.occupied.update(translated)
        board.entries.extend(dict(e, X=e['X'] + x + board.origin_x, Y=e['Y'] + y + board.origin_y)
                             for e in cell.entries)
        for name, (dx, dy, z, side) in cell.pads.items():
            vx, vy = DIRECTIONS[side]
            net = instance.inputs.get(name, f'{instance.name}.{name}')
            site = x + dx + vx, y + dy + vy, z
            pins[page][net].add(site)
            if name in cell.inputs:
                demand[net].add(page)
            else:
                drivers[net] = page
    channels = {name: i for i, name in enumerate(sorted(set(drivers) | set(demand)))}
    for instance, page, x, y in positions:
        board = boards[page]
        for name, (dx, dy, z, side) in instance.cell.pads.items():
            net = instance.inputs.get(name, f'{instance.name}.{name}')
            if not demand[net] and net not in outputs.values():
                continue
            vx, vy = DIRECTIONS[side]
            site = x + dx + vx, y + dy + vy, z
            if site in board.occupied or board.traces.get(site, {}).keys() - {channels[net]}:
                raise ValueError(f'元件 {instance.name}.{name} 的拼贴边拥挤：{site}')
            board.pad(site, channels[net], (side + 2) % 4, name in instance.cell.inputs)

    def inward(page, notch):
        board = boards[page]
        dx, dy = DIRECTIONS['ESWN'.index(notch.side)]
        return notch.x - dx - board.origin_x, notch.y - dy - board.origin_y, notch.level

    def free(page, notch, net):
        board = boards[page]
        pad = inward(page, notch)
        return pad not in board.occupied and set(board.traces.get(pad, {})) <= {channels[net]}

    def adjacent(page, notch):
        dx, dy = DIRECTIONS['ESWN'.index(notch.side)]
        x, y = origins[page]
        return island_at.get((x + notch.x // TILE_SIZE + dx, y + notch.y // TILE_SIZE + dy))

    def lane_of(page, notch):
        x, y = origins[page]
        along = notch.y + TILE_SIZE * y if notch.side in ('E', 'W') else notch.x + TILE_SIZE * x
        return along, notch.level


    def edge(page, net, notch, receive):
        kind = 'WireTransmitterReceiver' if receive else 'WireTransmitterSender'
        notches[page].remove(notch)
        pins[page][net].add(_edge(boards[page], kind, notch, channels[net], grounds[page], shared_pad=True))

    def distance(page, net, notch):
        px, py, pz = inward(page, notch)
        return min(abs(px - x) + abs(py - y) + 4 * abs(pz - z) for x, y, z in pins[page][net])

    # 每条外口用最近的开放凹口，优先选与元件线位匹配的建筑层。
    def public(page, net, name, receive):
        level, side, lane = public_levels.get(name), public_sides.get(name), public_lanes.get(name)
        options = [p for p in notches[page] if (level is None or p.level == level)
                   and (side is None or p.side == side) and free(page, p, net)
                   and (lane is None or lane == (p.y if p.side in ('E', 'W') else p.x))
                   and (p.side not in neighbors[page].values() if islands is None else adjacent(page, p) is None)]
        if not options:
            raise ValueError(f'大平台 {page + 1} 无公开凹口 {name}')
        option = min(options, key=lambda p: distance(page, net, p))
        edge(page, net, option, receive)
        interfaces['inputs' if receive else 'outputs'][name] = page, _pin_report(option, receive)

    for net in inputs:
        if not demand[net]:
            raise ValueError(f'公开输入没有消费者 {net}')
        drivers[net] = min(demand[net])
        public(drivers[net], net, net, True)
    seams = [(net, drivers[net], target) for net, consumers in demand.items() if consumers
             for target in sorted(consumers - {drivers[net]})]
    for net, origin, target in sorted(seams, key=lambda edge: edge not in seam_lanes and edge[0] not in seam_lanes):
        out_side = neighbors[origin].get(target)
        if islands is None and out_side is None:
            raise ValueError(f'{net} 跨越非相邻大平台 {origin + 1}→{target + 1}，请重划元件边界')
        in_side = neighbors[target].get(origin)
        incoming = {(p.side, lane_of(target, p)): p for p in notches[target] if free(target, p, net)
                    and (p.side == in_side if islands is None else adjacent(target, p) == origin)}
        lane = seam_lanes.get((net, origin, target), seam_lanes.get(net))
        options = ((p, incoming[key]) for p in notches[origin] if free(origin, p, net)
                   and (p.side == out_side if islands is None else adjacent(origin, p) == target)
                   and (lane is None or lane == ((p.y if p.side in ('E', 'W') else p.x), p.level))
                   and (key := ('WNES'['ESWN'.index(p.side)], lane_of(origin, p))) in incoming)
        match = min(options, key=lambda pair: distance(origin, net, pair[0]) + distance(target, net, pair[1]),
                    default=None)
        if match is None:
            raise ValueError(f'大平台 {origin + 1}→{target + 1} 板缝容量不足：{net}')
        edge(origin, net, match[0], False)
        edge(target, net, match[1], True)
    for name, net in outputs.items():
        public(drivers[net], net, name, False)
    entries = []
    for page, board in enumerate(boards):
        nets = pins[page]
        def priority(net):
            order = first.get((net, page), first.get(net, len(first)))
            return order, net in deferred, -len(nets[net]), net

        for name in sorted(nets, key=priority):
            points = sorted(nets[name])
            if len(points) < 2:
                continue
            root = {points[0]}
            for point in points[1:]:
                paths = board.tracks(channels[name]) - (board.pad_sites - root)
                if not _join(board, channels[name], point, paths | root, direct=True, protect_pads=True):
                    raise ValueError(f'大平台 {page + 1} 的拼贴边无法接通 {name} @ {point}')
                root.add(point)
        platform, = board.finish()['Entries']
        ix, iy = origins[page]
        entries.append(dict(platform, X=ix, Y=iy, Z=0))
    nodes = {n: (page, x + boards[page].origin_x, y + boards[page].origin_y, z)
             for n, (page, x, y, z) in locations.items()}
    document = {'V': 1137, 'BP': {'$type': 'Island', 'BinaryVersion': 1137, 'Entries': entries}}
    report: dict = dict(interfaces, nodes=nodes, cells={
        instance.name: (page, x, y, *instance.cell.size) for instance, page, x, y in positions
    })
    observe = {f'{instance.name}.{name}': (page, dict(X=x + dx + boards[page].origin_x,
                                                     Y=y + dy + boards[page].origin_y, L=z))
               for instance, page, x, y in positions for name, (dx, dy, z) in instance.cell.feedback.items()}
    if observe:
        report.update(observe=observe, feedback_cuts=tuple(observe))
    return Assembly(document, report, circuit, external, exports)
