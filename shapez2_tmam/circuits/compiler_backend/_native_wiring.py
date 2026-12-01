"""展平原生端口，保留与 Python 连接器相同的编号。"""

from array import array
from ctypes import POINTER, c_int64, c_size_t, c_uint32
from functools import cache

from ...mari.ports import PORTS
from ._native_library import native_library


@cache
def _load(library):
    connect = getattr(library, 'shapez_connect_pins', None)
    if connect is not None:
        connect.argtypes = (POINTER(c_int64), c_size_t, POINTER(c_int64), c_size_t, POINTER(c_uint32), c_size_t)
        connect.restype = None
    return connect


def _template(kind, turn, mirrored):
    ports = PORTS[kind]
    rows = []
    start = 0
    for category, group in enumerate(ports):
        for i, (direction, x, y, z) in enumerate(group):
            if mirrored:
                y, direction = -y, -direction % 4
            x, y = ((x, y), (-y, x), (-x, -y), (y, -x))[turn]
            anchor = start + (i if category != 2 else 2 if kind == 'WireBridge' and i >= 2 else 0)
            rows.extend((x, y, z, (direction + turn) % 4, category, anchor))
        start += len(group)
    return rows, tuple(len(group) for group in ports)


def connect_pins(wiring, normalize_kind):
    connect = _load(native_library())
    if connect is None:
        return False
    templates = array('q')
    entries = array('q')
    layouts = {}
    kinds = {}
    outputs = []
    offsets = [(20 * p.get('X', 0), 20 * p.get('Y', 0), 20 * p.get('Z', 0)) for p in wiring.platforms]
    start = 0
    for i, ((_, entry), (pi, x, y, z)) in enumerate(zip(wiring.entries, wiring.sites, strict=True)):
        raw = entry['T']
        key = raw, entry.get('R', 0)
        layout = layouts.get(key)
        if layout is None:
            kind = kinds.get(raw)
            if kind is None:
                kind = normalize_kind(entry)
                kinds[raw] = kind
            if kind not in PORTS:
                raise ValueError(f"缺少端口定义：{raw}，位置 {wiring.sites[i]}")
            rows, counts = _template(kind, key[1], raw.endswith('Mirrored'))
            begin = len(templates) // 6
            templates.extend(rows)
            layout = layouts[key] = begin, len(templates) // 6, counts
        begin, end, (out, inp, wire) = layout
        dx, dy, dz = offsets[pi]
        entries.extend((x + dx, y + dy, z + dz, begin, end))
        a, b, c = start + out, start + out + inp, start + out + inp + wire
        wiring.pins[i] = [list(range(start, a)), list(range(a, b)), list(range(b, c))]
        if out:
            outputs.append((start, i, out))
        start = c
    parent = (c_uint32 * start)()
    entry_data = (c_int64 * len(entries)).from_buffer(entries)
    template_data = (c_int64 * len(templates)).from_buffer(templates)
    connect(entry_data, len(entries) // 5, template_data, len(templates) // 6, parent, start)
    wiring.parent = parent[:]
    for node, i, count in outputs:
        for port in range(count):
            wiring.drivers[wiring.parent[node + port]].append((i, port))
    return True
