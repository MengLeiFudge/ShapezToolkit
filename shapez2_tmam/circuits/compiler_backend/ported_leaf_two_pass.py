"""用四线时钟树和板缝连接叶端锁存、发生器与两遍验证器。"""

import argparse
import json
from collections import defaultdict
from functools import lru_cache
from pathlib import Path

from . import _write_blueprint
from ._leaf_floor import LeafFloor
from ._leaf_layout import _size
from ._parallel import compute_scope
from .ported_assembly import _wire_corridor
from .ported_floor_overlay import wire_in_place
from .ported_floor_wires import _end, _notch, _shift, orient
from .ported_join import join_components
from .ported_kg_support import _board
from .ported_leaf_snapshot import FIELDS
from .ported_pin_enum import _timing
from .prefix_scan_wiring import _native_island

_CLOCKS = ('p0', 'p1', 'p2', 'armed')
_CLOCK_AXES = (8, 9, 10, 11)
_HANDSHAKE = (('run', 'method_run'), ('reset', 'bus_reset'), ('bus_address', 'bus_address'),
              ('bus_ack', 'bus_ack'), ('bus_request', 'bus_request'))
_APPROACH = (('core', 'gen_leaf_done'), ('core', 'gen_cand_opcode'),
             (None, 'verify_ext_reset'), (None, 'verify_target'), (None, 'verify_feed_request'),
             ('core', 'verify_factory_run'), ('core', 'verify_status'), ('core', 'verify_fault'),
             ('core', 'verify_finished'), ('core', 'gen_cand_color'), ('core', 'gen_cand_address'),
             ('core', 'verify_method_run'))


def _load(path):
    return orient(({'BP': _native_island(path)}, json.loads(path.with_suffix('.json').read_text(encoding='utf-8'))))


def _path(*turns):
    tiles = [turns[0]]
    for x, y in turns[1:]:
        a, b = tiles[-1]
        if a != x and b != y:
            raise ValueError('时钟走廊两点之间须沿单轴布线')
        while (a, b) != (x, y):
            a += (x > a) - (x < a)
            b += (y > b) - (y < b)
            tiles.append((a, b))
    return tiles


@lru_cache(maxsize=None)
def _clock_board(in_side, exits, control):
    inputs = {name: _notch(in_side, axis, 0) for name, axis in zip(_CLOCKS, _CLOCK_AXES, strict=True)}
    outputs, wires = {}, {}
    for direction, axes in exits:
        for name, axis in zip(_CLOCKS, axes, strict=True):
            port = f'{name}_{direction}'
            outputs[port] = _notch(direction, axis, 0)
            wires[port] = name
    if control:
        name, receive, send, axis, layer = control
        inputs[name] = _notch(receive, 8, 1)
        outputs[f'{name}_joined'] = _notch(send, axis, layer)
        wires[f'{name}_joined'] = name
    return _board(*_wire_corridor('Foundation_1x1', wires, inputs, outputs))


def _clock_tree(components):
    ends = {}
    for name, component in components.items():
        ports = [_end(component, 'inputs', signal) for signal in _CLOCKS]
        if len({p[:2] for p in ports}) != 1 or any(p[3] != 0 for p in ports):
            raise ValueError(f'{name} 的四线时钟凹口须位于同一岛格的建筑层 0')
        tile, side, _, _ = ports[0]
        ends[name] = _shift(tile, side), (side + 2) % 4, tuple(p[2] for p in ports)
    gen, _, _ = ends['gen']
    snap, _, _ = ends['snapshot']
    verify, _, _ = ends['verify']
    west = min(-5, verify[0] - 3)
    # 在锁存板一端引入时钟，缩短捕获到实体发包的最长依赖链。
    root = west, snap[1]
    split = gen[1] + 2
    paths = (_path(root, (west, split), (gen[0], split), gen), _path(root, snap),
             _path(root, (west, verify[1]), verify))
    parents, children = {}, defaultdict(dict)
    for path in paths:
        for tile, following in zip(path, path[1:]):
            side = next(d for d in range(4) if _shift(tile, d) == following)
            parents[following] = (side + 2) % 4
            children[tile][side] = _CLOCK_AXES, following
    parents[root] = 2
    names = {tile: f'clock{i}' for i, tile in enumerate(parents)}
    external: dict[str, str] = {signal: names[root] for signal in _CLOCKS}
    controls = {'snapshot': ('hold', 3), 'verify': ('start', 1)}
    tile, side, _, _ = _end(components['gen'], 'inputs', 'run')
    if _shift(tile, side) == gen:
        controls['gen'] = 'run', 0
    for name, (tile, side, axes) in ends.items():
        children[tile][side] = axes, name
    boards = dict(components)
    for tile, side in parents.items():
        exits = children[tile]
        control = None
        for _, target in exits.values():
            if target in controls:
                signal, outside = controls[target]
                _, _, axis, layer = _end(components[target], 'inputs', signal)
                control = signal, outside, ends[target][1], axis, layer
                external[signal] = names[tile]
        boards[names[tile]] = (*_clock_board(side, tuple((d, axes) for d, (axes, _) in exits.items()), control), tile)
    links = [(names[tile], f'{signal}_{side}', names.get(target, target), signal)
             for tile, exits in children.items() for side, (_, target) in exits.items() for signal in _CLOCKS]
    links.extend((external[signal], f'{signal}_joined', part, signal) for part, (signal, _) in controls.items())
    return join_components(boards, links), external


@compute_scope()
def build(snapshot, recipe, verifier):
    """合装已导出的三件蓝图与同名接口表，验证原生板缝和相位窗口。"""
    snap, gen, verify = map(_load, (snapshot, recipe, verifier))
    width, height = _size(gen)
    vw, vh = _size(verify)
    parts = {'gen': (*gen, (0, 0)), 'verify': (*verify, (4, height + 5)), 'snapshot': (*snap, (9, -4))}
    (bp, report), external = _clock_tree(parts)
    nets = {('core', f'verify_{source}'): [('core', f'{external.get(target, "gen")}_{target}')]
            for target, source in _HANDSHAKE}
    for name in gen[1]['outputs']:
        sink = 'method_done' if name == 'leaf_done' else name
        nets['core', f'gen_{name}'] = [('core', f'verify_{sink}')]
    for name in FIELDS:
        nets['core', f'snapshot_{name}'] = [('core', f'gen_{name}')]
    bounds = -12, -12, max(width, 4 + vw) + 10, height + 5 + vh + 10
    blueprint, result = wire_in_place({'core': (bp, report, (0, 0))}, nets, {}, bounds, blank_cost=-0.75,
                                      route_attempts=25, route_first=_APPROACH, check_single_input=True,
                                      floor_factory=LeafFloor)
    clock_ports = {f'{part}_{name}': name for name, part in external.items()}
    for side in ('inputs', 'outputs', 'observe'):
        ports = result[side]
        for name in tuple(ports):
            key = name.removeprefix('core_').removeprefix('verify_').removeprefix('snapshot_')
            if side == 'inputs':
                key = clock_ports.get(key, key)
            if key != name:
                if key in ports:
                    raise ValueError(f'叶端合装端口名称重复：{key}')
                ports[key] = ports.pop(name)
    result.update(component='leaf-two-pass-linked', feedback_cuts=list(result['observe']), clock=_timing(blueprint, result))
    if result['clock']['phase_ticks'] > 3000:
        raise ValueError('叶端合装超出 3,000 刻/相的时钟预算')
    return blueprint, result


def main():
    parser = argparse.ArgumentParser(description='合装叶端锁存、配方发生器与两遍验证器')
    for name in ('snapshot', 'recipe', 'verifier', 'output'):
        parser.add_argument(f'--{name}', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(args.snapshot, args.recipe, args.verifier), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
