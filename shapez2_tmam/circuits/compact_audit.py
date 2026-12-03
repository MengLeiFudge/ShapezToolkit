"""从最终原生蓝图与同名接口表复核《整厂紧凑电路硬规则》。

审计只读已导出的 ``.spz2bp`` 与相邻 ``.json``：几何直接取原生平台可建区与岛格，
不做完整 ``Wiring`` 追线，也不重跑回放，单次审计目标在数秒内结束。
逐频道追源只在候选规模（<= 120 板）时启用，超规模或追源失败按失败关闭处理，
不因元数据缺失而跳过对应门槛。
"""

import argparse
from collections import Counter
from functools import cache
from itertools import product
import json
from pathlib import Path
from statistics import median
import sys

from ..blueprint_web.codec import decode
from ..mari.blueprint import DIRECTIONS, _kind, _rotate
from ..mari.ports import OPERATIONS, PORTS
from .foundations import (
    FOUNDATION_CHUNKS,
    foundation_origin,
    foundation_tiles,
    platform_ground,
    platform_interior,
)

_LEVELS = 3
_ISLAND_LAYERS = frozenset({0, 1, 2})
_COMPUTE = frozenset(OPERATIONS) | frozenset(kind for kind in PORTS if kind.startswith("Virtual"))
_SHORT = frozenset({"WireTransmitterSender", "WireTransmitterReceiver"})
_RADIO = frozenset({"ControlledSignalReceiver", "ControlledSignalTransmitter", "WireGlobalTransmitterReceiver"})
_WIRE = frozenset(kind for kind in PORTS if PORTS[kind][2]) | _SHORT
_LARGE = frozenset({"3x3", "2x4", "2x3", "2x2"})
_GAP = range(2, 6)  # 短距飞线可证明的唯一间距，最远 5 格

# 门槛逐条对应《整厂紧凑电路硬规则》第 1～7 类。
LIMITS = {
    "platforms": 120,
    "single_share": 0.08,
    "large_island_share": 0.80,
    "pure_wire_boards": 4,
    "pure_wire_share": 0.05,
    "density_mean": 0.50,
    "density_weighted": 0.50,
    "density_median": 0.50,
    "density_min_board": 0.25,
    "density_min_compute": 0.35,
    "density_high_share": 0.25,
    "density_high_value": 0.60,
    "buildings_per_board": 1500,
    "wire_cell_share": 0.80,
    "fill": 0.80,
    "tail_fill": 0.75,
    "hole_cells": 36,
    "radio_endpoints": 37,
    "phase_ticks": 3072,
}
_SCOPE_LIMITS = {
    'factory': LIMITS,
    'leaf-success': LIMITS | {'platforms': 23, 'pure_wire_boards': 1, 'radio_endpoints': 0, 'compute_devices': 9250},
    'r3-combinational': LIMITS | {'platforms': 40, 'radio_endpoints': 0},
    'r3-sequential': LIMITS | {'platforms': 40, 'radio_endpoints': 0},
}
_SCOPE_LABELS = {'factory': '整厂', 'leaf-success': '叶端与两遍验证区', 'r3-combinational': 'R3 组合部件',
                 'r3-sequential': 'R3 时序部件'}
_AT_MOST = ("platforms", "single_share", "pure_wire_boards", "pure_wire_share", "wire_cell_share", "radio_endpoints")
_AT_LEAST = (
    "large_island_share",
    "density_mean",
    "density_weighted",
    "density_median",
    "density_min_board",
    "density_min_compute",
    "density_high_share",
    "buildings_per_board",
    "fill",
    "tail_fill",
)


def _values(value):
    """兼容第 5 版嵌套封装（``Entries.$values``）。"""
    return value["$values"] if isinstance(value, dict) else value


@cache
def _islands(kind, rotation):
    """岛格相对平台锚点的偏移；锚点按原生 ``foundation_origin`` 定，不补零原点。"""
    origin = foundation_origin(kind, rotation)
    return tuple((origin[0] + dx, origin[1] + dy) for dx, dy in foundation_tiles(kind, rotation))


@cache
def _buildable(kind, rotation):
    """常规建筑可建区与凹口区，坐标与建筑 ``X``/``Y`` 同框。"""
    interior = platform_interior(kind, rotation)
    ground = platform_ground(kind, rotation)
    return interior, ground, ground - interior


def _size_class(kind, rotation):
    width, height = (max(axis) + 1 for axis in zip(*foundation_tiles(kind, rotation), strict=True))
    short, long = sorted((width, height))
    return f"{short}x{long}"


def _footprint(entry, kind):
    """建筑占格；未知建筑返回 ``None``，由调用方判失败。"""
    x, y, z = (entry.get(key, 0) for key in ("X", "Y", "L"))
    if kind in _RADIO:
        return [(x + dx, y + dy, z + dz) for dx in (-1, 0, 1) for dy in (-1, 0, 1) for dz in range(_LEVELS)]
    if kind in ("Display2x2", "Display3x3"):
        side = int(kind[7])
        return [
            (x + dx, y + dy, z)
            for dx, dy in (_rotate(i, -j, entry.get("R", 0)) for i in range(side) for j in range(side))
        ]
    if kind == "VirtualHalvesSwapper":
        dx, dy = _rotate(0, 1 if entry["T"].endswith("Mirrored") else -1, entry.get("R", 0))
        return [(x, y, z), (x + dx, y + dy, z)]
    if kind not in PORTS:
        return None
    height = 1 + max((port[3] for port in PORTS[kind][2]), default=0)
    return [(x, y, z + dz) for dz in range(height)]


def _largest_empty(empty, width, height):
    """最大全空矩形（直方图扫描），面积相同取更靠上、更靠左者。"""
    best = {"area": 0, "x": 0, "y": 0, "width": 0, "height": 0}
    heights = [0] * width
    for row in range(height):
        for column in range(width):
            heights[column] = heights[column] + 1 if (column, row) in empty else 0
        stack = []
        for column in range(width + 1):
            value = heights[column] if column < width else 0
            start = column
            while stack and stack[-1][1] > value:
                left, tall = stack.pop()
                area = tall * (column - left)
                if area > best["area"]:
                    best = {"area": area, "x": left, "y": row - tall + 1, "width": column - left, "height": tall}
                start = left
            stack.append((start, value))
    return best


def _outside_connected(blank, width, height):
    """从外框向内连通的空白；剩下的才是封闭空洞。"""
    border = [cell for cell in blank if not 0 < cell[0] < width - 1 or not 0 < cell[1] < height - 1]
    seen, stack = set(border), list(border)
    while stack:
        x, y = stack.pop()
        for dx, dy in DIRECTIONS:
            cell = (x + dx, y + dy)
            if cell in blank and cell not in seen:
                seen.add(cell)
                stack.append(cell)
    return seen


def _holes(used, width, height):
    """最大封闭空白矩形、中央裁边区最大空白矩形与封闭空洞格数。"""
    blank = {(x, y) for x in range(width) for y in range(height)} - used
    inside = blank - _outside_connected(blank, width, height)
    inset_x, inset_y = -(-width // 10), -(-height // 10)
    central = {(x, y) for x, y in blank if inset_x <= x < width - inset_x and inset_y <= y < height - inset_y}
    return _largest_empty(inside, width, height), _largest_empty(central, width, height), len(inside)


def _region(cells):
    """整片区域的外框填充率与空洞，单位为岛格。"""
    xs, ys = [x for x, _, _ in cells], [y for _, y, _ in cells]
    left, top = min(xs), min(ys)
    width, height = max(xs) - left + 1, max(ys) - top + 1
    used = {(x - left, y - top) for x, y, _ in cells}
    blank, central, enclosed = _holes(used, width, height)
    return {
        "cells": len(used),
        "outline": f"{width}x{height}",
        "fill": len(used) / (width * height),
        "holes": blank,
        "central": central,
        "enclosed_cells": enclosed,
        "origin": (left, top),
    }


def _board(index, platform, entries):
    """单板实测：占格、可建区核对、纯走线类别与短距端点标记。"""
    kind, rotation = platform["T"], platform.get("R", 0)
    interior, ground, notch = _buildable(kind, rotation)
    x0, y0, z0 = platform.get("X", 0), platform.get("Y", 0), platform.get("Z", 0)
    cells, layers, counts = set(), Counter(), Counter()
    wire_cells = wire_buildings = radios = errors = unknown = duplicated = 0
    shorts = []
    for entry in entries:
        entry_kind = _kind(entry)
        counts[entry_kind] += 1
        footprint = _footprint(entry, entry_kind)
        if footprint is None:
            unknown += 1
            continue
        wire = entry_kind in _WIRE
        allowed = ground if entry_kind in _SHORT else interior
        for cell in footprint:
            x, y, level = cell
            if (x, y) not in allowed or not 0 <= level < _LEVELS:
                errors += 1
                continue
            duplicated += cell in cells
            cells.add(cell)
            layers[level] += 1
            wire_cells += wire
        wire_buildings += wire
        radios += entry_kind in _RADIO
        if entry_kind in _SHORT:
            site = (
                x0 * 20 + entry.get("X", 0),
                y0 * 20 + entry.get("Y", 0),
                z0 * 20 + entry.get("L", 0),
                entry.get("R", 0),
            )
            shorts.append((entry_kind, site, (entry.get("X", 0), entry.get("Y", 0)) in notch))
    logic = sum(count for entry_kind, count in counts.items() if entry_kind in _COMPUTE)
    pure = bool(entries) and not logic and not radios and wire_buildings == len(entries)
    return {
        "index": index,
        "platform": index + 1,
        "kind": kind,
        "size": _size_class(kind, rotation),
        "rotation": rotation,
        "x": x0,
        "y": y0,
        "z": z0,
        "islands": len(foundation_tiles(kind, rotation)),
        "buildings": len(entries),
        "logic": logic,
        "compute_devices": logic + counts['ConstantSignal'],
        "compute": bool(logic),
        "pure_wire": pure,
        "cells": len(cells),
        "capacity": len(ground) * _LEVELS,
        "density": len(cells) / (len(ground) * _LEVELS) if ground else 0.0,
        "wire_cells": wire_cells,
        "radios": radios,
        "shorts": shorts,
        "layers": dict(layers),
        "errors": errors,
        "unknown": unknown,
        "duplicated": duplicated,
        "island_cells": {(x0 + dx, y0 + dy, z0) for dx, dy in _islands(kind, rotation)},
    }


def _adjacent(first, second):
    """两块板在同一岛层且存在岛格边相邻。"""
    if first["z"] != second["z"]:
        return False
    near = {(x + dx, y + dy, first["z"]) for x, y, _ in first["island_cells"] for dx, dy in DIRECTIONS}
    return bool(near & second["island_cells"])


def _short_links(rows, open_ports=()):
    """世界站点核短距飞线：唯一收发配对、间距 <= 5、跨板落真实凹口且板相邻。"""
    senders, receivers = {}, []
    for row in rows:
        for kind, site, notch in row["shorts"]:
            if kind == "WireTransmitterSender":
                senders[site] = (row["index"], notch)
            else:
                receivers.append((site, row["index"], notch))
    outcome, links, used = Counter(), [], Counter()
    for (x, y, z, direction), sink, sink_notch in receivers:
        dx, dy = DIRECTIONS[direction]
        found = [(key, gap) for gap in _GAP if (key := (x - gap * dx, y - gap * dy, z, direction)) in senders]
        if not found and (x, y, z, direction) in open_ports:
            continue
        if len(found) != 1:
            outcome['unpaired' if not found else 'ambiguous'] += 1
            continue
        key, gap = found[0]
        source, source_notch = senders[key]
        used[key] += 1
        outcome["local" if source == sink else f"gap{gap}"] += 1
        links.append(
            {
                "from": source,
                "to": sink,
                "gap": gap,
                "adjacent": source == sink or (gap == 5 and source_notch and sink_notch and _adjacent(rows[source], rows[sink])),
                "sender": key,
                "receiver": (x, y, z, direction),
            }
        )
    outcome["fanout"] = sum(count - 1 for count in used.values() if count > 1)
    outcome['unpaired'] += sum(key not in used and key not in open_ports for key in senders)
    outcome['public_paired'] = sum(link['sender'] in open_ports or link['receiver'] in open_ports for link in links)
    return outcome, links


def _series(pure, links):
    """统计经原生凹口互联的纯走线板簇。"""
    parent = {row['index']: row['index'] for row in pure}

    def root(index):
        while parent[index] != index:
            parent[index] = parent[parent[index]]
            index = parent[index]
        return index

    for link in links:
        source, sink = link['from'], link['to']
        if source in parent and sink in parent:
            parent[root(source)] = root(sink)
    groups = Counter(root(index) for index in parent)
    chains = Counter(count for count in groups.values())
    return {
        "chains": sum(1 for count in groups.values() if count > 1),
        "linked_boards": sum(count for count in groups.values() if count > 1),
        "longest": max(groups.values(), default=0),
        "sizes": dict(sorted(chains.items())),
    }


def _dead_wires(wiring):
    sources, sinks = set(), set()
    for outputs, inputs, _ in wiring.pins.values():
        sources.update(wiring._find(pin) for pin in outputs)
        sinks.update(wiring._find(pin) for pin in inputs)
    live = sources & sinks
    return sum(bool(pins[2]) and not any(wiring._find(pin) in live for pin in pins[2])
               for pins in wiring.pins.values())


def _native_checks(rows, platforms, sheet, max_platforms):
    """先用平台门槛筛掉旧大图，再对候选追原生频道、端口与局部反馈。"""
    if len(rows) > max_platforms:
        return None, f'超过 {max_platforms} 板'
    from ..mari.blueprint import Wiring
    from .compiler_backend.ported_assembly import public_port_access
    from .compiler_backend.ported_pin_enum import _timing
    from .compiler_backend.stream_verify import feedback_links
    from .compiler_frontend.pin_candidate_closure import _radio_ports

    try:
        wiring = Wiring({'Entries': platforms})
        senders, receivers = Counter(), Counter()
        for _, is_sender, channel, _ in _radio_ports(wiring):
            (senders if is_sender else receivers)[channel] += 1
        cycles, compact_jumps = feedback_links(wiring)
        blocked = sum(port['blocked_by'] is not None for port in public_port_access(wiring))
        dead_wires = _dead_wires(wiring)
        cuts = sheet.get('feedback_cuts')
        timing = None
        if cuts:
            observe = {name: sheet['observe'][name] for name in cuts}
            timing = _timing({'BP': {'Entries': platforms}}, sheet | {'observe': observe})
    except (ValueError, KeyError, IndexError) as error:
        return None, f'追线失败：{error}'
    return {'senders': dict(senders), 'receivers': dict(receivers), 'compact_feedback_jumps': compact_jumps,
            'feedback_components': cycles, 'blocked_ports': blocked, 'dead_wires': dead_wires,
            'timing': timing}, None


def _manifest(path):
    return json.loads(Path(path).read_text(encoding="utf-8")) if Path(path).exists() else None


def _need(violations, rule, detail):
    violations.append({"rule": rule, "actual": None, "limit": None, "detail": detail})


def _at_most(violations, rule, actual, limit, detail):
    if actual is None or actual > limit:
        violations.append({"rule": rule, "actual": actual, "limit": limit, "detail": detail})


def _at_least(violations, rule, actual, limit, detail):
    if actual is None or actual < limit:
        violations.append({"rule": rule, "actual": actual, "limit": limit, "detail": detail})


def _equals(violations, rule, actual, expected, detail):
    if actual != expected:
        violations.append({"rule": rule, "actual": actual, "limit": expected, "detail": detail})


def _declared_ports(rows, sheet, violations):
    present = {(row['index'], site): kind for row in rows for kind, site, notch in row['shorts'] if notch}
    declared = set()
    for group, expected in (('inputs', 'WireTransmitterReceiver'), ('outputs', 'WireTransmitterSender')):
        table = sheet.get(group)
        if not isinstance(table, dict):
            _need(violations, 'interface_table', f'缺少公开端口表 {group}')
            continue
        for name, value in table.items():
            try:
                index, pin = value
                if type(index) is not int or not 0 <= index < len(rows):
                    raise ValueError('板号越界')
                x, y, z, rotation = (pin.get(key, 0) for key in ('X', 'Y', 'L', 'R'))
                row = rows[index]
                site = (row['x'] * 20 + x, row['y'] * 20 + y, row['z'] * 20 + z, rotation)
                if site in declared or present.get((index, site)) != expected:
                    raise ValueError('凹口缺失、方向类型不符或重复')
            except (AttributeError, TypeError, ValueError):
                _need(violations, 'interface_table', f'无法核对公开端口 {group}.{name}')
                continue
            declared.add(site)
    return declared


def audit(blueprint, manifest_path=None, *, scope='factory'):
    """审计一份原生蓝图，返回逐板明细、指标与总闸 ``compact_pass``。

    ``manifest_path`` 省略时读取同目录同名 ``.json``；接口表缺失或字段不全
    记为违规，物理指标仍照常实测输出。部件板号为从 0 起的原生平台序号。
    """
    blueprint = Path(blueprint)
    sheet_path = Path(manifest_path) if manifest_path else blueprint.with_suffix(".json")
    if scope not in _SCOPE_LIMITS:
        raise ValueError(f'未知紧凑审计范围 {scope}')
    limits = _SCOPE_LIMITS[scope]
    factory = scope == 'factory'
    combinational = scope == 'r3-combinational'
    label = _SCOPE_LABELS[scope]
    raw = _values(decode(blueprint.read_text(encoding="utf-8-sig")).body.get("Entries")) or []
    if not raw:
        raise ValueError(f"{blueprint.name} 没有电路平台")
    platforms, rows = [], []
    for index, platform in enumerate(raw):
        kind = platform["T"]
        if kind not in FOUNDATION_CHUNKS or platform.get("R", 0) not in range(4):
            raise ValueError(f"{blueprint.name} 的 P{index + 1} 使用不支持的平台或朝向：{kind}")
        entries = _values(platform.get("B", {}).get("Entries")) or []
        platforms.append({**platform, "B": {**platform.get("B", {}), "Entries": entries}})
        rows.append(_board(index, platform, entries))

    sheet = _manifest(sheet_path)
    violations = []
    owner = {}
    if sheet is None:
        _need(violations, "interface_table", f"缺少接口表 {sheet_path.name}")
    else:
        for name, boards in (sheet.get("components") or {}).items():
            for index in boards or []:
                if not 0 <= index < len(rows):
                    _need(violations, "interface_table", f"部件 {name} 的板号 {index} 越界")
                    continue
                owner.setdefault(index, []).append(name)
        for key in ("components", "corridor_boards", "channels", "timing", "global_radio_endpoints"):
            if key not in sheet:
                _need(violations, "interface_table", f"接口表缺少 {key}")
        for key, measured in (
            ("platforms", len(rows)),
            ("island_tiles", sum(r["islands"] for r in rows)),
            ("building_entries", sum(r["buildings"] for r in rows)),
        ):
            if key in sheet and sheet[key] != measured:
                _equals(violations, "interface_table", sheet[key], measured, f"接口表 {key} 与原生不符")

    sizes = Counter(row["size"] for row in rows)
    island_total = sum(row["islands"] for row in rows)
    compute = [row for row in rows if row["compute"]]
    compute_islands = sum(row["islands"] for row in compute)
    large_islands = sum(row["islands"] for row in compute if row["size"] in _LARGE)
    densities = [row["density"] for row in rows]
    used_3d = sum(row["cells"] for row in rows)
    capacity = sum(row["capacity"] for row in rows)
    pure = [row for row in rows if row["pure_wire"]]
    wire_cells = sum(row["wire_cells"] for row in rows)
    radio = sum(row["radios"] for row in rows)

    # 岛格归属：越界岛层、重复占用与逐层区域一次扫完。
    overlaps, stratum = Counter(), {}
    owners = {}
    for row in rows:
        if row["z"] not in _ISLAND_LAYERS:
            overlaps["z"] += 1
        stratum.setdefault(row["z"], set()).update(row["island_cells"])
        for cell in row["island_cells"]:
            if cell in owners:
                overlaps["tiles"] += 1
            else:
                owners[cell] = row["index"]
    regions = {z: _region(cells) for z, cells in sorted(stratum.items())}
    occupied = owners.keys()
    whole = _region(occupied)
    unowned = [row for row in rows if row['index'] not in owner and row['index'] not in (sheet or {}).get('corridor_boards', ())]
    if unowned:
        _at_most(violations, 'unregistered_boards', len(unowned), 0, '全部平台应登记职责')
    open_ports = () if factory else _declared_ports(rows, sheet or {}, violations)
    outcome, links = _short_links(rows, open_ports)
    stranded = [link for link in links if not link['adjacent']]
    native, native_reason = _native_checks(rows, platforms, sheet or {}, limits['platforms'])

    tail_boards = set(((sheet or {}).get("components") or {}).get("tail") or ())
    tail = None
    tail_cells = {cell for row in rows if row['index'] in tail_boards for cell in row['island_cells']}
    if tail_cells:
        tail = _region(tail_cells)
    elif factory:
        _need(violations, "tail_region", "接口表未登记 tail 部件板号，尾部门槛无法免除")

    metrics = {
        "platforms": len(rows),
        "island_cells": island_total,
        "building_entries": sum(r["buildings"] for r in rows),
        'compute_devices': sum(row['compute_devices'] for row in rows),
        "sizes": dict(sorted(sizes.items())),
        "single_share": sizes["1x1"] / len(rows),
        "large_island_share": large_islands / compute_islands if compute_islands else 0.0,
        "compute_island_share": compute_islands / island_total if island_total else 0.0,
        "pure_wire_boards": len(pure),
        "pure_wire_1x1": sum(row["size"] == "1x1" for row in pure),
        "pure_wire_share": len(pure) / len(rows),
        "pure_wire_island_share": sum(r["islands"] for r in pure) / island_total if island_total else 0.0,
        "density_mean": sum(densities) / len(densities),
        "density_weighted": used_3d / capacity if capacity else 0.0,
        "density_median": median(densities),
        "density_min_board": min(densities),
        "density_min_compute": min((r["density"] for r in compute), default=0.0),
        "density_high_share": (sum(r["density"] >= LIMITS["density_high_value"] for r in compute) / len(compute))
        if compute
        else 0.0,
        "buildings_per_board": sum(r["buildings"] for r in rows) / len(rows),
        "wire_cell_share": wire_cells / used_3d if used_3d else 0.0,
        "radio_endpoints": radio,
        "radio_boards": sum(1 for row in rows if row["radios"]),
        "registered_components": len(owner),
        "unregistered_boards": len(unowned),
        "unregistered_1x1": sum(1 for row in unowned if row["size"] == "1x1"),
        "short_links": dict(outcome),
        "short_cross": sum(1 for link in links if link["from"] != link["to"]),
        "short_stranded": len(stranded),
        "geometry_errors": sum(r["errors"] for r in rows),
        "unknown_footprints": sum(r["unknown"] for r in rows),
        "duplicate_cells": sum(r["duplicated"] for r in rows),
        "overlaps": dict(overlaps),
        "island_layers": sorted(stratum),
        "fill": whole["fill"],
        "holes": whole["holes"],
        "central": whole["central"],
        "enclosed_cells": whole["enclosed_cells"],
        "outline": whole["outline"],
        "island_regions": regions,
        "levels": {level: sum(row["layers"].get(level, 0) for row in rows) for level in range(_LEVELS)},
        "tail": tail,
        'tail_fill': tail['fill'] if tail else None,
        "phase_ticks": ((sheet or {}).get("timing") or {}).get("phase_ticks"),
        "master_margin": (sheet or {}).get("master_margin"),
        "native_proof": native,
    }
    metrics["pure_wire_series"] = _series(pure, links)

    for key in _AT_MOST:
        _at_most(violations, key, metrics.get(key), limits[key], key)
    for key in _AT_LEAST:
        if key != 'tail_fill' or factory:
            _at_least(violations, key, metrics.get(key), limits[key], key)
    if metrics["pure_wire_island_share"] > LIMITS["pure_wire_share"]:
        _at_most(
            violations,
            "pure_wire_island_share",
            metrics["pure_wire_island_share"],
            LIMITS["pure_wire_share"],
            "纯走线板岛格占比上限",
        )
    if scope == 'leaf-success':
        _equals(violations, 'compute_devices', metrics['compute_devices'], limits['compute_devices'],
                '叶端与两遍验证区必须覆盖完整生产网表')
    if metrics["pure_wire_1x1"]:
        _at_most(violations, "pure_wire_1x1", metrics["pure_wire_1x1"], 0, "1x1 纯走线板必须为 0")
    if metrics.get("pure_wire_series", {}).get("chains"):
        _at_most(violations, "pure_wire_series", metrics["pure_wire_series"]["chains"], 0, "纯走线板不得串联")
    layers = [(f"岛层 Z={z}", region) for z, region in regions.items()] if len(regions) > 1 else []
    for region_label, region in [(label, whole), ('尾区', tail)] + layers:
        if region is None:
            continue
        _at_most(violations, 'hole_cells', region['holes']['area'], limits['hole_cells'], f'{region_label}最大封闭空白矩形')
        _at_most(
            violations, 'hole_cells', region['central']['area'], limits['hole_cells'],
            f'{region_label}中央裁边区最大空白矩形'
        )
    _equals(violations, 'planar_first', metrics['island_layers'], [0], '首版整厂按 Z=[0] 验收')
    if sheet is not None:
        from .compiler_backend.ported_auto_scan import CLOCK_CHANNEL
        from .compiler_backend.ported_factory_gateway import RX, TX

        clock = set((sheet.get('timing') or {}).get('clock_channels') or ())
        clock_channels = set(range(CLOCK_CHANNEL, CLOCK_CHANNEL + 6)) if factory else set()
        _equals(violations, 'clock_channels', sorted(clock), sorted(clock_channels), '审计范围允许的时钟频道')
        _equals(
            violations,
            "radio_endpoints",
            sheet.get("global_radio_endpoints"),
            radio,
            "接口表登记无线端点与原生实测不符，内部数据无线可能非 0",
        )
        if native is None:
            _need(violations, 'native_proof', f'{native_reason}，无法通过原生追线门禁')
        else:
            allowed_channels = (('receivers', RX), ('senders', TX)) if factory else (('receivers', {}), ('senders', {}))
            for side, allowed in allowed_channels:
                actual = native[side]
                declared = (sheet.get('channels') or {}).get('transmitters' if side == 'senders' else side, {})
                if not isinstance(declared, dict) or set(declared.values()) != set(actual) - clock_channels:
                    _need(violations, 'channel_proof', f'{side} 接口表频道与原生不一致')
                if set(actual) - (set(allowed.values()) | clock_channels) or set(actual.values()) - {1}:
                    _need(violations, 'channel_proof', f'{side} 使用了内部无线或复用了端点')
                if not clock_channels <= set(actual):
                    _need(violations, 'channel_proof', f'{side} 缺少共享时钟端点')
            _equals(violations, 'radio_endpoints', sum(map(sum, (native[s].values() for s in ('receivers', 'senders')))),
                    radio, '原生可追源的无线端点计数')
            for rule in ('blocked_ports', 'compact_feedback_jumps', 'dead_wires'):
                _at_most(violations, rule, native[rule], 0, rule)
            if combinational:
                _at_most(violations, 'feedback_components', native['feedback_components'], 0, '组合部件须无反馈')
            elif native['timing'] is None:
                _need(violations, 'native_timing', '缺少原生反馈切点，无法确认采样余量')
            else:
                depth = native['timing']['feedback_depth']
                phase_ticks = metrics['phase_ticks']
                window = limits['phase_ticks'] if factory or type(phase_ticks) is not int else phase_ticks
                _at_most(violations, 'required_phase_ticks', native['timing']['phase_ticks'], window,
                         '按原生接线求出的相位宽度')
                _equals(violations, 'master_margin', metrics['master_margin'], 3 * window - 8 * depth,
                        '采样余量须与原生接线相符')
        if not combinational:
            if factory:
                _equals(violations, 'phase_ticks', metrics['phase_ticks'], limits['phase_ticks'], '主时钟每相刻数')
            else:
                phase_ticks = metrics['phase_ticks']
                if type(phase_ticks) is not int or not 1 <= phase_ticks <= limits['phase_ticks']:
                    _need(violations, 'phase_ticks', '分区有线时钟每相须在 1 至 3,072 刻内')
            _at_least(violations, 'master_margin', metrics['master_margin'], 1, '主时钟采样余量须为正')
    for key in ("geometry_errors", "unknown_footprints", "duplicate_cells", "short_stranded"):
        if metrics[key]:
            _at_most(violations, key, metrics[key], 0, key)
    if overlaps.get("z"):
        _at_most(violations, "island_layers", overlaps["z"], 0, "平台岛层超出 Z=0..2")
    if overlaps.get("tiles"):
        _at_most(violations, "overlap", overlaps["tiles"], 0, "平台岛格重叠")
    if any(outcome[key] for key in ('unpaired', 'ambiguous', 'fanout', 'public_paired')):
        _at_most(
            violations,
            "short_pairing",
            sum(outcome[key] for key in ('unpaired', 'ambiguous', 'fanout', 'public_paired')),
            0,
            "短距飞线须唯一配对且不分叉",
        )

    return {
        "blueprint": str(blueprint),
        "interface_table": str(sheet_path),
        "compact_pass": not violations,
        **({} if factory else {'scope': scope}),
        "violations": violations,
        "metrics": metrics,
        "boards": [{key: value for key, value in row.items() if key not in ("shorts", "island_cells")} for row in rows],
    }


def report(result):
    """把审计结果排成逐条门槛的文本表。"""
    found = Counter(item["rule"] for item in result["violations"])
    metrics = result["metrics"]
    scope = result.get('scope', 'factory')
    limits = _SCOPE_LIMITS[scope]
    lines = [
        f"蓝图 {Path(result['blueprint']).name}，接口表 {Path(result['interface_table']).name}",
        f"compact_pass: {'true' if result['compact_pass'] else 'false'}",
    ]
    for key in _AT_MOST + _AT_LEAST:
        if scope != 'factory' and key == 'tail_fill':
            continue
        value = metrics.get(key)
        if value is None:
            lines.append(f"违规  {key}: 未登记")
            continue
        shown = f'{value:,.2f}' if key == 'buildings_per_board' else (
            f'{value:.2%}' if isinstance(value, float) else f'{value:,}')
        direction = "<=" if key in _AT_MOST else ">="
        mark = "违规" if found[key] else "通过"
        lines.append(f'{mark}  {key}: {shown}（要求 {direction} {limits[key]}）')
    if scope == 'leaf-success':
        mark = '违规' if found['compute_devices'] else '通过'
        lines.append(f"{mark}  compute_devices: {metrics['compute_devices']:,}（要求 {limits['compute_devices']:,}）")
    series = metrics.get("pure_wire_series") or {}
    lines.append(
        f"{_SCOPE_LABELS[scope]} {metrics['platforms']:,} 板 / "
        f"{metrics['island_cells']:,} 岛格 / "
        f"{metrics['building_entries']:,} 建筑，外框 {metrics['outline']}，填充率 {metrics['fill']:.2%}"
    )
    lines.append(
        f"最大封闭空白矩形 {metrics['holes']['area']} 格，中央裁边区 {metrics['central']['area']} 格，"
        f"封闭空洞合计 {metrics['enclosed_cells']} 格"
    )
    tail = metrics["tail"]
    if tail:
        lines.append(
            f"尾部功能区 {tail['cells']:,} 岛格，外框 {tail['outline']}，填充率 {tail['fill']:.2%}，"
            f"最大封闭空白矩形 {tail['holes']['area']} 格，中央裁边区 {tail['central']['area']} 格"
        )
    lines.append(
        f"平台尺寸 {metrics['sizes']}，纯走线板 {metrics['pure_wire_boards']:,} 块"
        f"（1x1 {metrics['pure_wire_1x1']:,} 块，串联链 {series.get('chains', 0)} 条）"
    )
    lines.append(
        f"短距飞线 {metrics['short_links']}，无线端点 {metrics['radio_endpoints']}，岛层 {metrics['island_layers']}"
    )
    for item in result["violations"][:40]:
        lines.append(f"违规 {item['rule']}: 实测 {item['actual']}，门槛 {item['limit']} · {item['detail']}")
    if len(result["violations"]) > 40:
        lines.append(f"其余 {len(result['violations']) - 40} 条违规见 --json 输出")
    return "\n".join(lines)


def main(argv=None):
    parser = argparse.ArgumentParser(description="按整厂紧凑硬规则审计最终原生蓝图与同名接口表。")
    parser.add_argument(
        "blueprint",
        nargs="?",
        default="shapez2_tmam/blueprints/电路/四象限五层/factory-v1.spz2bp",
        help="原生 .spz2bp；默认审计四象限五层整厂",
    )
    parser.add_argument("--manifest", help="接口表路径；默认为同目录同名 .json")
    parser.add_argument('--scope', choices=tuple(_SCOPE_LIMITS), default='factory',
                        help='审计完整整厂、叶端与两遍验证区、R3 组合部件或 R3 时序部件')
    parser.add_argument("--json", action="store_true", help="输出完整 JSON 结果")
    arguments = parser.parse_args(argv)
    result = audit(arguments.blueprint, arguments.manifest, scope=arguments.scope)
    print(json.dumps(result, ensure_ascii=False, indent=2) if arguments.json else report(result))
    return 0 if result["compact_pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
