"""将有序组合段布到同高的相邻平台，用对齐板缝传递活跃信号。"""

from concurrent.futures import ProcessPoolExecutor
from graphlib import TopologicalSorter
from time import perf_counter

from ..circuit import Ref
from ..foundations import foundation_origin, foundation_tiles, platform_interior
from .ported_join import join_components
from .ported_layout import Notch, _layout
from .ported_replay import BatchReplay


_FOUNDATIONS = (('Foundation_1x3', 1), ('Foundation_2x3', 1), ('Foundation_3x3', 0))
_SLOTS = tuple((y + row * 20, z) for z in (0, 1, 2) for y in (8, 10, 9, 11) for row in (0, -1, 1))


def _prepare(stages):
    after = set(stages[-1][1].outputs)
    prepared = []
    for name, model, inbound, outbound in reversed(stages):
        reads = {inbound.get(key, key): net for key, net in model.inputs.items()}
        written = {outbound.get(key, key): net for key, net in model.outputs.items()}
        carried = after - written.keys()
        next_net = max(model.nets.values(), default=-1) + 1
        for key in sorted(carried):
            if key not in reads:
                reads[key] = next_net
                next_net += 1
        writes = {**{key: reads[key] for key in sorted(carried)}, **{key: net for key, net in written.items() if key in after}}
        part = model.slice(set(model.gates), reads, writes)
        part.lane_nets = model.lane_nets
        prepared.append((name, part))
        after = set(reads)
    return list(reversed(prepared))


def _slots(previous, keys):
    result = {key: value for key, value in previous.items() if key in keys}
    free = (port for port in _SLOTS if port not in result.values())
    for key in keys:
        if key not in result:
            result[key] = next(free, None)
            if result[key] is None:
                raise ValueError(f'三岛格板缝最多容纳 {len(_SLOTS)} 路，本段需要 {len(keys)} 路')
    return result


def _place(name, model, inbound, outbound):
    count = len(model.gates)
    units = model.units()
    lanes_count = len(model.lane_nets)
    profile = ((8, 0), (18, 1), (33, 0), (43, 2))
    layouts = (_FOUNDATIONS[1], _FOUNDATIONS[0], _FOUNDATIONS[2]) if count >= 28 else _FOUNDATIONS
    last = None
    for kind, rotation in layouts:
        ground = platform_interior(kind, rotation)
        left, right = min(x for x, _ in ground) - 1, max(x for x, _ in ground) + 1
        inputs = {key: Notch(left, y, z, 'W') for key, (y, z) in inbound.items()}
        outputs = {key: Notch(right, y, z, 'E') for key, (y, z) in outbound.items()}
        lanes = tuple(profile[i % len(profile)] for i in range(lanes_count))
        aligned = tuple(lanes[i] if i >= len(model.outputs) else
                        (max(3, min(48, 17 + port.y)), port.level)
                        for i, port in enumerate(outputs.values()) if i < lanes_count)
        if len(aligned) != lanes_count:
            aligned = lanes
        for chosen, stride, front, spread in ((lanes, 3, 3, True), (aligned, 3, 4, True), (lanes, 2, 2, False),
                                               (lanes, 3, 7, True), (lanes, 4, 5, True)):
            try:
                return _layout(model, units, kind, rotation, stride, chosen, inputs, outputs,
                               front=front, align_columns=spread, route_budget=1200)
            except ValueError as error:
                last = error
    raise ValueError(f'{name} 的 {count} 门及 {len(inbound)} 入 / {len(outbound)} 出未布通：{last}')


def _normalize(bp, layout):
    board = bp['BP']['Entries'][0]
    left, top = foundation_origin(board['T'], board.get('R', 0))
    board.update(X=-left, Y=-top)
    report = {side: {key: (0, port) for key, port in layout[side].items()} for side in ('inputs', 'outputs')}
    report['building_entries'] = layout['building_entries']
    return bp, report


def _width(bp):
    return max(board.get('X', 0) + foundation_origin(board['T'], board.get('R', 0))[0] +
               max(a for a, _ in foundation_tiles(board['T'], board.get('R', 0))) + 1
               for board in bp['BP']['Entries'])


def _cuts(model):
    groups = {n: frozenset((n,)) for n in model.gates}
    for writers in model.writers.values():
        if len(writers) > 1:
            group = frozenset(writers)
            for n in writers:
                groups[n] = group
    deps = {group: {groups[writer] for n in group for arg in model.gates[n].inputs if isinstance(arg, Ref)
                    for writer in model.writers[model.nets[arg]] if writer not in group}
            for group in groups.values()}
    left, candidates = set(), []
    nets = set(model.inputs.values()) | model.live
    for group in TopologicalSorter(deps).static_order():
        left.update(group)
        right = model.gates.keys() - left
        if not right:
            break
        boundary = [net for net in sorted(nets) if model.writers[net] <= left and
                    (net in model.outputs.values() or set(model.readers[net]) & right)]
        if len(boundary) > len(_SLOTS):
            continue
        score = 2 * max(len(left), len(right)) + len(boundary)
        candidates.append((score, len(left), left.copy(), right, boundary))
    return sorted(candidates, key=lambda row: row[:2])


def _wide_profile(model, inbound, outbound):
    kind, rotation = 'Foundation_3x3', 0
    ins = {key: Notch(-18, y, z, 'W') for key, (y, z) in inbound.items()}
    outs = {key: Notch(37, y, z, 'E') for key, (y, z) in outbound.items()}
    profiles = (((4, 0), (9, 1), (21, 0), (28, 2)), ((7, 0), (20, 1), (32, 2), (43, 1)),
                ((3, 0), (15, 1), (30, 0), (46, 2)))
    for lanes in profiles:
        if len(model.lane_nets) == 20:
            lanes = tuple((y + i // 3, (z + i % 3) % 3) for y, z in lanes for i in range(5))
        elif len(model.lane_nets) != 4:
            continue
        for stride, front in ((3, 5), (4, 3), (3, 7), (2, 3), (4, 6)):
            try:
                return _layout(model, model.units(), kind, rotation, stride, lanes, ins, outs,
                               front=front, align_columns=True, route_budget=1500)
            except ValueError:
                continue
    return None


def place_stage(name, model, inbound, outbound):
    try:
        return _normalize(*_place(name, model, inbound, outbound))
    except ValueError as earlier:
        issue = earlier
    if len(model.gates) >= 60 and max(len(inbound), len(outbound)) >= 26:
        wide = _wide_profile(model, inbound, outbound)
        if wide is not None:
            return _normalize(*wide)
    for _, _, left, right, boundary in _cuts(model)[:4]:
        signals = {f'net{net}': net for net in boundary}
        fixed = {model.inputs[key]: site for key, site in inbound.items()}
        seam = _slots({key: fixed[net] for key, net in signals.items() if net in fixed}, signals)
        first = model.slice(left, model.inputs, signals)
        second = model.slice(right, signals, model.outputs)
        try:
            a, ar = _normalize(*_place(f'{name} 前板', first, inbound, seam))
            b, br = _normalize(*_place(f'{name} 后板', second, seam, outbound))
        except ValueError as error:
            issue = error
            continue
        links = [('front', key, 'back', key) for key in seam]
        bp, report = join_components({'front': (a, ar, (0, 0)), 'back': (b, br, (_width(a), 0))}, links)
        for side, prefix in (('inputs', 'front_'), ('outputs', 'back_')):
            report[side] = {key.removeprefix(prefix): value for key, value in report[side].items()}
        return bp, report
    raise ValueError(f'{name} 板缝切分失败：{issue}') from issue


def build(stages, *, place=place_stage, workers=1):
    """所有状态沿东侧板缝前馈。最终仅暴露首段入参与末段结果。"""
    if workers < 1:
        raise ValueError('布线进程数须为正整数')
    start = perf_counter()
    stages = _prepare(stages)
    inputs = _slots({}, stages[0][1].inputs)
    jobs = []
    for name, model in stages:
        output = _slots(inputs, model.outputs)
        jobs.append((name, model, inputs, output))
        inputs = output
    if workers == 1:
        routed = [place(*job) for job in jobs]
    else:
        with ProcessPoolExecutor(max_workers=min(workers, len(jobs))) as pool:
            tasks = [pool.submit(place, *job) for job in jobs]
            routed = [task.result() for task in tasks]
    components, links = {}, []
    previous = None
    x = 0
    for (name, _, inbound, _), (bp, layout) in zip(jobs, routed, strict=True):
        components[name] = bp, layout, (x, 0)
        if previous is not None:
            links.extend((previous, key, name, key) for key in inbound)
        x += _width(bp)
        previous = name
    bp, report = join_components(components, links)
    for side, anchor in (('inputs', stages[0][0]), ('outputs', stages[-1][0])):
        report[side] = {key.removeprefix(anchor + '_'): port for key, port in report[side].items()}
    report.update(layout_seconds=round(perf_counter() - start, 4), dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report
