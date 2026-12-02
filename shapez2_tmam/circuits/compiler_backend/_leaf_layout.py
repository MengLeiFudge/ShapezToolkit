"""将叶端发生器分成六个宏块，再按相向端口接线。"""

from ast import literal_eval
from collections import Counter, defaultdict
from copy import deepcopy
from functools import partial
from math import exp, sqrt
from random import Random

from ._leaf_floor import LeafFloor
from ._parallel import ordered_map
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import _end, _shift, footprint, orient

_ROWS = (('pair', 'column', 'material'), ('state', 'packet', 'release'))
_POSITIONS = {name: (x, y) for y, row in enumerate(_ROWS) for x, name in enumerate(row)}
_MACROS: tuple[str, ...] = ('state', 'pair', 'column', 'material', 'release', 'packet')
_SEEDS = {'state': 43, 'pair': 38, 'column': 37, 'material': 37, 'release': 37, 'packet': 37}
_FACES = {('column', 'selector'): 1, ('column', 'dense_role'): 0, ('state', 'busy'): 0,
          ('packet', 'selector'): 3, ('material', 'dense_role'): 2, ('packet', 'busy'): 2}


def _group(name):
    if name.startswith(('pair_', 'column', 'join_pair')):
        return 'pair'
    if name.startswith(('release_stage_code', 'release_address', 'release_rom', 'release_word', 'release_step_code',
                        'release_a', 'release_b', 'release_destination', 'release_opcode')):
        return 'release'
    if name.startswith(('dense_opcode', 'dense_base', 'dense_flush', 'dense_fire', 'dense_layer_opcode',
                        'dense_finish', 'append_opcode', 'join_', 'packet_', 'opcode', 'bus_publish')):
        return 'packet'
    if name.startswith(('clock', 'store_', 'ack', 'bus_state', 'route', 'stream', 'job_next', 'work_next', 'step_next')):
        return 'state'
    if name.startswith(('read_', 'turn_', 'label_', 'simple_', 'pin_', 'base_', 'upper_', 'tail', 'dense_row',
                        'dense_anchor', 'corner_append', 'append_row')):
        return 'material'
    return 'column'


def _graph(parts, inputs):
    origins = {}
    for name, (_, report) in parts.items():
        for field in report['outputs']:
            if field in origins:
                raise ValueError(f'叶端信号 {field} 有多个来源')
            origins[field] = name, field
    nets = defaultdict(list)
    for name, (_, report) in parts.items():
        for field in report['inputs']:
            source = origins.get(field, (None, field))
            if source[0] is None and field not in inputs:
                raise ValueError(f'叶端信号 {field} 缺少来源')
            nets[source].append((name, field))
    return origins, nets


def _tiles(parts):
    return set().union(*(footprint(p) for p in parts[0]['BP']['Entries']))


def _size(part):
    tiles = _tiles(part)
    return max(x for x, _ in tiles) + 1, max(y for _, y in tiles) + 1


def _distance(a, b):
    return abs(a[0] - b[0]) + abs(a[1] - b[1])


def _pack(parts, nets, seed, *, spacing=1):
    sizes = {name: _size(part) for name, part in parts.items()}
    names = sorted(parts, key=lambda name: (-sizes[name][1], -sizes[name][0], name))
    width = max(max(w for w, _ in sizes.values()),
                round(sqrt(sum((w + spacing) * (h + spacing) for w, h in sizes.values()))))
    x = y = height = 0
    coords, shelves, lanes, adjacent = {}, defaultdict(list), defaultdict(dict), defaultdict(list)
    for (part, field), targets in nets.items():
        for target, signal in targets:
            if target == part:
                continue
            weight = 1 / sqrt(len(targets))
            lanes[part][target] = lanes[part].get(target, 0) + weight
            lanes[target][part] = lanes[target].get(part, 0) + weight
            adjacent[part].append(('outputs', field, target, signal))
            adjacent[target].append(('inputs', signal, part, field))
    for name in names:
        w, h = sizes[name]
        if x + w > width:
            x, y, height = 0, y + height + spacing, 0
        coords[name] = x, y
        shelves[w, h].append(name)
        x += w + spacing
        height = max(height, h)

    def cost(name, point, skip):
        return sum(weight * _distance(point, coords[other]) for other, weight in lanes[name].items() if other != skip)

    rng = Random(seed)
    for trial in range(10_000):
        a = rng.choice(names)
        b = rng.choice(shelves[sizes[a]])
        if a == b:
            continue
        x, y = coords[a], coords[b]
        change = cost(a, y, b) + cost(b, x, a) - cost(a, x, b) - cost(b, y, a)
        heat = 8 * (1 - trial / 10_000) ** 2 + 0.1
        if change <= 0 or rng.random() < exp(-change / heat):
            coords[a], coords[b] = y, x
    placed = {name: (*part, coords[name]) for name, part in parts.items()}
    for _ in range(2):
        for name in names:
            def price(candidate):
                result = 0
                for side, port, peer, signal in adjacent[name]:
                    local = _end(candidate, side, port)
                    remote = _end(placed[peer], 'inputs' if side == 'outputs' else 'outputs', signal)
                    result += _distance(_shift(*local[:2]), _shift(*remote[:2]))
                return result
            rotations = range(4) if sizes[name][0] == sizes[name][1] else (0, 2)
            placed[name] = min(((*orient(parts[name], turn), coords[name]) for turn in rotations), key=price)
    right = max(coords[n][0] + sizes[n][0] for n in names)
    bottom = max(coords[n][1] + sizes[n][1] for n in names)
    return placed, (-3, -3, right + 3, bottom + 3)


def _faces(name, nets, inputs, outputs):
    def toward(other):
        x, y = _POSITIONS[name]
        a, b = _POSITIONS[other]
        if a != x:
            return 0 if a > x else 2
        return 1 if b > y else 3

    faces = {}
    for (owner, field), targets in nets.items():
        source = _group(owner) if owner is not None else None
        sinks = Counter(_group(other) for other, _ in targets)
        local = sinks.pop(name, 0)
        if source == name:
            if sinks:
                faces[field] = toward(sinks.most_common(1)[0][0])
            elif field in outputs:
                faces[field] = 1
        elif local:
            if source is None and field in inputs:
                faces[field] = 1 if name == 'state' else 3
            elif source is not None:
                faces[field] = toward(source)
    return faces | {field: side for (owner, field), side in _FACES.items() if owner == name}


def _wire(parts, nets, published, bounds, floor_factory, *, blank_cost, route_attempts, retries, priority=(),
          check_single_input=True):
    for attempt in range(retries):
        try:
            return wire_in_place(deepcopy(parts), nets, published, bounds, blank_cost=blank_cost, route_attempts=route_attempts,
                                 route_first=priority, check_single_input=check_single_input, floor_factory=floor_factory)
        except ValueError as error:
            key, mark, _ = str(error).partition(' 至 ')
            if not mark or attempt + 1 == retries:
                raise
            source = literal_eval(key)
            priority = (source, *(field for field in priority if field != source))
    raise ValueError('叶端板缝未通')


def _macro(task):
    parts, nets, name, inputs, outputs = task
    selected = {part: value for part, value in parts.items() if _group(part) == name}
    inner, published = defaultdict(list), {}
    for origin, targets in nets.items():
        owner, field = origin
        local = [endpoint for endpoint in targets if endpoint[0] in selected]
        if owner in selected:
            inner[origin] = local
            if len(local) != len(targets) or field in outputs:
                published[origin] = field
        elif local:
            inner[None, field] = local
    for part, (_, report) in selected.items():
        for field in report['outputs']:
            if field in outputs:
                inner.setdefault((part, field), [])
                published[part, field] = field
    placed, bounds = _pack(selected, {source: targets for source, targets in inner.items() if source[0] is not None},
                           _SEEDS[name])
    state = name == 'state'
    floor = partial(LeafFloor, faces=_faces(name, nets, inputs, outputs), use_jumps=not state)
    result = _wire(placed, inner, published, bounds, floor, blank_cost=2 if state else 3, route_attempts=52, retries=15)
    return orient(trim_unused_wires(*result))


def assemble(parts, clock_strip, inputs, outputs):
    _, nets = _graph(parts, inputs)
    state_parts = {name: value for name, value in parts.items() if name != 'clock' and not name.startswith('store_')}
    state_parts['clock_strip'] = clock_strip
    _, state_nets = _graph(state_parts, inputs)
    tasks = ((state_parts, state_nets, name, inputs, outputs) if name == 'state'
             else (parts, nets, name, inputs, outputs) for name in _MACROS)
    macros = dict(zip(_MACROS, ordered_map(_macro, tasks), strict=True))
    origins, nets = _graph(macros, inputs)
    placed, y = {}, 0
    for row in _ROWS:
        x = height = 0
        for name in row:
            component = macros[name]
            w, h = _size(component)
            placed[name] = *component, (x, y)
            x += w + 1
            height = max(height, h)
        y += height + 1
    tiles = set().union(*(footprint(p, offset) for bp, _, offset in placed.values() for p in bp['BP']['Entries']))
    bounds = -7, -7, max(x for x, _ in tiles) + 8, max(y for _, y in tiles) + 8

    def span(source):
        local = _shift(*_end(placed[source[0]], 'outputs', source[1])[:2])
        return max((_distance(local, _shift(*_end(placed[name], 'inputs', port)[:2]))
                    for name, port in nets[source]), default=0)

    priority = sorted((source for source in nets if source[0] is not None), key=span, reverse=True)
    planned = {source: targets for source, targets in nets.items() if source[0] is not None or len(targets) > 1}
    published = {origins[field]: field for field in outputs if origins[field] in nets}
    result = trim_unused_wires(*_wire(placed, planned, published, bounds, LeafFloor, blank_cost=2, route_attempts=40,
                                     retries=6, priority=priority))
    if set(result[1]['inputs']) != set(inputs) or set(result[1]['outputs']) != set(outputs):
        raise ValueError('叶端候选总线的公开口与接口表不符')
    return result
