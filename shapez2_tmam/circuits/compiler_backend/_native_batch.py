"""将回放网表与公开信号编组为本地批更新所需的连续缓冲区。"""

from ctypes import POINTER, Structure, byref, c_bool, c_char_p, c_int64, c_size_t, c_uint32, c_uint64, c_uint8, c_void_p
from functools import cache
from hashlib import sha256
from weakref import finalize

from ...mari.shapes import Shape
from ...mari.signals import CONFLICT, Color
from ._native_library import native_library

_U32 = POINTER(c_uint32)
_OPS = {name: i for i, name in enumerate((
    'merge', 'literal', 'if', 'not', 'and', 'or', 'xor', 'compare', 'analyze', 'unstack',
    'rotate', 'rotate_ccw', 'cut_right', 'pin', 'stack', 'swap', 'paint', 'crystal', 'radio_rx', 'radio_tx',
))}
_RING = 24
_ABSENT = -(1 << 63)


class _Request(Structure):
    _fields_ = [('start', c_int64), ('ticks', c_size_t), ('pattern', POINTER(c_uint8)),
                ('pattern_len', c_size_t), ('values', _U32), ('points', _U32),
                ('point_count', c_size_t), ('radio', _U32), ('radio_count', c_size_t), ('trace', c_uint8),
                ('offsets', POINTER(c_size_t)), ('change_count', POINTER(c_size_t))]


@cache
def _api(library):
    if not hasattr(library, 'shapez_native_abi') or library.shapez_native_abi() != 2:
        return None
    signatures = (
        ('new', c_void_p, c_size_t, c_size_t), ('free', None, c_void_p),
        ('configure', None, c_void_p, _U32, c_size_t, _U32, c_size_t, c_size_t),
        ('intern', c_uint32, c_void_p, c_char_p, c_size_t),
        ('signal', c_size_t, c_void_p, c_uint32, c_void_p),
        ('idle', c_bool, c_void_p), ('send', None, c_void_p, c_uint32, c_size_t, c_int64, c_uint32),
        ('radio', c_int64, c_void_p, c_uint32, c_size_t, _U32),
        ('run', c_uint64, c_void_p, POINTER(_Request), _U32),
    )
    if all(hasattr(library, f'shapez_replay_{name}') for name in ('checkpoint', 'restore')):
        signatures += (('checkpoint', c_size_t, c_void_p, c_void_p, c_size_t),
                       ('restore', c_int64, c_void_p, c_char_p, c_size_t))
    if hasattr(library, 'shapez_replay_periodic_clock'):
        signatures += (('periodic_clock', c_bool, c_void_p, _U32, c_size_t, c_size_t),)
    functions = {}
    for name, result, *args in signatures:
        function = getattr(library, 'shapez_replay_' + name)
        function.restype = result
        function.argtypes = tuple(args)
        functions[name] = function
    return functions


def configured_replay():
    return _api(native_library())


class NativeReplay:
    def __init__(self, api, nodes, order, inputs, outputs, quadrants, max_layers):
        self._api = api
        self._width = quadrants
        self._height = max_layers
        self._handle = api['new'](quadrants, max_layers)
        finalize(self, api['free'], self._handle)
        self._values = [None, CONFLICT, 0, 1]
        self._ids = {value: i for i, value in enumerate(self._values)}
        external = tuple(dict.fromkeys(inputs.values()))
        ranks = {node: i for i, node in enumerate((*order, *external))}
        self._labels = {name: ranks[node] for name, node in outputs.items()}
        names = {node: name for name, node in inputs.items()}
        self._inputs = tuple(names[node] for node in external)
        self._points = {}
        rows = []
        terms = []
        for node in order:
            op, args, config, ports = nodes[node]
            if len(args) > 2 or not 1 <= ports <= 2:
                raise ValueError(f'本地回放不支持 {op} 的端口数')
            config = self._encode(config) if op == 'literal' else config
            ends = [len(terms)]
            for arg in args:
                terms.extend(2 * ranks[source] + port for source, port in arg)
                ends.append(len(terms))
            ends.extend([len(terms)] * (3 - len(ends)))
            rows.extend((_OPS[op], config, *ends))
        row_buffer = (c_uint32 * len(rows))(*rows)
        term_buffer = (c_uint32 * len(terms))(*terms)
        api['configure'](self._handle, row_buffer, len(order), term_buffer, len(terms), len(external))
        if 'checkpoint' in api:
            layout = repr((quadrants, max_layers, len(rows), len(terms), self._inputs, sorted(self._labels.items())))
            digest = sha256(layout.encode())
            digest.update(row_buffer)
            digest.update(term_buffer)
            self._layout = digest.digest()

    def periodic_clock(self, labels: tuple[str, ...], period: int):
        """在周期边界核实独立信号源的全状态重复，再复用其真实波形。"""
        if not labels or not 1 <= period < (1 << 63):
            raise ValueError('周期信号源需要公开输出名与正整数周期')
        if 'periodic_clock' not in self._api:
            raise ValueError('本地回放库缺少周期信号源接口')
        points = (c_uint32 * len(labels))(*(self._labels[name] for name in labels))
        if not self._api['periodic_clock'](self._handle, points, len(labels), period):
            raise ValueError('周期信号源不可独立回放')

    def checkpoint(self) -> bytes:
        """保存批边界状态与所属网表的指纹。"""
        if 'checkpoint' not in self._api:
            raise ValueError('本地回放库缺少检查点接口')
        export = self._api['checkpoint']
        size = export(self._handle, None, 0)
        if not size:
            raise ValueError('回放尚未到达有效的批边界')
        buffer = (c_uint8 * size)()
        if export(self._handle, buffer, size) != size:
            raise ValueError('检查点长度发生变化')
        payload = bytes(buffer)
        return self._layout + sha256(payload).digest() + payload

    def restore(self, data: bytes) -> int:
        """在尚未运行的同一网表中恢复完整批边界。"""
        if 'restore' not in self._api:
            raise ValueError('本地回放库缺少检查点接口')
        layout, checksum, payload = data[:32], data[32:64], data[64:]
        if layout != self._layout or checksum != sha256(payload).digest():
            raise ValueError('检查点校验失败或网表不匹配')
        tick = self._api['restore'](self._handle, payload, len(payload))
        if tick < 0:
            raise ValueError('无法恢复检查点')
        return tick

    def _encode(self, signal):
        try:
            return self._ids[signal]
        except KeyError:
            pass
        if isinstance(signal, int):
            magnitude = abs(signal)
            data = b'i' + bytes((signal < 0,)) + magnitude.to_bytes((magnitude.bit_length() + 7) // 8, 'big')
        elif isinstance(signal, Shape):
            if not 1 <= len(signal.layers) <= self._height or any(len(row) != self._width for row in signal.layers):
                raise ValueError('回放信号的图形尺寸与网表不一致')
            data = b's' + ''.join(cell for row in signal.layers for cell in row).encode('ascii')
            if len(data) != 1 + 2 * self._width * len(signal.layers):
                raise ValueError('回放图形格必须使用两字符编码')
        elif isinstance(signal, Color):
            data = b'c' + signal.code.encode('ascii')
        else:
            raise TypeError(f'未知信号 {signal!r}')
        ident = self._api['intern'](self._handle, data, len(data))
        self._ids[signal] = ident
        return ident

    def _decode(self, ident):
        if ident >= len(self._values):
            self._values.extend([...] * (ident + 1 - len(self._values)))
        value = self._values[ident]
        if value is ...:
            length = self._api['signal'](self._handle, ident, None)
            data = (c_uint8 * length)()
            self._api['signal'](self._handle, ident, data)
            bits = bytes(data)
            kind = bits[:1]
            if kind == b'i':
                value = int.from_bytes(bits[2:], 'big') * (-1 if bits[1] else 1)
            elif kind == b'c':
                value = Color(bits[1:].decode('ascii'))
            else:
                cells = tuple(bits[i:i + 2].decode('ascii') for i in range(1, length, 2))
                value = Shape(tuple(cells[i:i + self._width] for i in range(0, len(cells), self._width)))
            self._values[ident] = value
            self._ids[value] = ident
        return value

    def idle(self):
        return self._api['idle'](self._handle)

    def run(self, start, ticks, pattern, values, labels, radio, trace):
        points = self._points.get(labels)
        if points is None:
            points = (c_uint32 * len(labels))(*(self._labels[name] for name in labels))
            self._points[labels] = points
        signals = (c_uint32 * len(self._inputs))(*(self._encode(values[name]) for name in self._inputs))
        events = [item for channel, value in radio.items() for item in (channel, self._encode(value))]
        phase = (c_uint8 * len(pattern))(*pattern)
        injected = (c_uint32 * len(events))(*events)
        result = (c_uint32 * ((ticks if trace else 1) * len(points)))()
        changes = trace == 'changes'
        offsets = (c_size_t * (ticks if changes else 0))()
        count = (c_size_t * 1)()
        request = _Request(start, ticks, phase, len(phase), signals, points, len(points), injected, len(radio),
                           2 if changes else int(trace), offsets, count)
        error = self._api['run'](self._handle, byref(request), result)
        if error:
            raise ValueError(f'未知比较方式：{error - 1}')
        if not trace:
            return dict(zip(labels, map(self._decode, result)))
        if changes:
            return [(offsets[i], dict(zip(labels, map(self._decode, result[i * len(labels):(i + 1) * len(labels)]))))
                    for i in range(count[0])]
        if not labels:
            return [{} for _ in range(ticks)]
        return [dict(zip(labels, map(self._decode, result[i:i + len(labels)])))
                for i in range(0, len(result), len(labels))]

    def send(self, channel, slot, event):
        if not 0 <= slot < _RING:
            raise KeyError(slot)
        stamp, signal = event
        self._api['send'](self._handle, channel, slot, stamp, self._encode(signal))

    def radio(self, channel, slot):
        if not 0 <= slot < _RING:
            raise KeyError(slot)
        ident = c_uint32()
        stamp = self._api['radio'](self._handle, channel, slot, byref(ident))
        if stamp == _ABSENT:
            raise KeyError(slot)
        return stamp, self._decode(ident.value)


class RadioHistory:
    def __init__(self, replay, channel):
        self._replay = replay
        self._channel = channel

    def __getitem__(self, slot):
        return self._replay.radio(self._channel, slot)

    def __setitem__(self, slot, event):
        self._replay.send(self._channel, slot, event)

    def get(self, slot, default=None):
        try:
            return self[slot]
        except KeyError:
            return default


class RadioHistories:
    def __init__(self, replay):
        self._replay = replay

    def __getitem__(self, channel):
        return RadioHistory(self._replay, channel)
