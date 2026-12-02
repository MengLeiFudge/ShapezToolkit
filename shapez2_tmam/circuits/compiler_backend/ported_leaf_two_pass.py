"""用四线时钟树和板缝连接叶端锁存、发生器与两遍验证器。"""

import argparse
import json
from collections import defaultdict, deque
from functools import lru_cache
from pathlib import Path

from . import _write_blueprint
from ._leaf_floor import LeafFloor
from ._leaf_layout import _size
from ._parallel import compute_scope
from .ported_assembly import _wire_corridor
from .ported_floor_overlay import wire_in_place
from .ported_floor_wires import _end, _notch, _shift, footprint, orient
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
    for name, receive, send, axis, layer in control:
        inputs[name] = _notch(receive, 8, 1)
        outputs[f'{name}_joined'] = _notch(send, axis, layer)
        wires[f'{name}_joined'] = name
    return _board(*_wire_corridor('Foundation_1x1', wires, inputs, outputs))


def _extend_clock_tree(target, parents, children, occupied):
    if target in occupied:
        raise ValueError('时钟输入的对向岛格已占用')
    if target in parents:
        return
    tiles = occupied | parents.keys() | {target}
    xs, ys = zip(*tiles, strict=True)
    left, right, top, bottom = min(xs) - 1, max(xs) + 1, min(ys) - 1, max(ys) + 1
    queue, toward = deque([target]), {target: None}
    while queue:
        tile = queue.popleft()
        for side in range(4):
            other = _shift(tile, side)
            x, y = other
            if not (left <= x <= right and top <= y <= bottom) or other in toward or other in occupied:
                continue
            reverse = (side + 2) % 4
            if other in parents:
                if parents[other] == reverse:
                    continue
                root, direction, link = other, reverse, tile
                while link is not None:
                    parents[link] = (direction + 2) % 4
                    children[root][direction] = _CLOCK_AXES, link
                    root = link
                    link = toward[link]
                    if link is not None:
                        direction = next(d for d in range(4) if _shift(root, d) == link)
                return
            toward[other] = tile
            queue.append(other)
    raise ValueError('新增时钟支路被围住')


def _clock_tree(components, extra_controls=None, *, factory_edge=False):
    ends = {}
    for name, component in components.items():
        if not set(_CLOCKS).intersection(component[1]['inputs']):
            continue
        ports = [_end(component, 'inputs', signal) for signal in _CLOCKS]
        if len({p[:2] for p in ports}) != 1 or any(p[3] != 0 for p in ports):
            raise ValueError(f'{name} 的四线时钟凹口须位于同一岛格的建筑层 0')
        tile, side, _, _ = ports[0]
        ends[name] = _shift(tile, side), (side + 2) % 4, tuple(p[2] for p in ports)
    gen, _, _ = ends['gen']
    snap, _, _ = ends['snapshot']
    verify, _, _ = ends['verify']
    parents, children = {}, defaultdict(dict)
    if factory_edge:
        # 整厂从快照东侧入线，验证器由同一主时钟的独立支线就近入板。
        root = 17, snap[1] - 1
        parents[root] = 3
        occupied = {tile for bp, _, offset in components.values() for platform in bp['BP']['Entries']
                    for tile in footprint(platform, offset)} | {verify, _shift(root, 3)}
        for name, (tile, _, _) in ends.items():
            if name != 'verify':
                _extend_clock_tree(tile, parents, children, occupied)
        parents[verify] = 2
    else:
        west = min(-5, verify[0] - 3)
        root = west, snap[1]
        split = gen[1] + 2
        paths = (_path(root, (west, split), (gen[0], split), gen), _path(root, snap),
                 _path(root, (west, verify[1]), verify))
        for path in paths:
            for tile, following in zip(path, path[1:]):
                side = next(d for d in range(4) if _shift(tile, d) == following)
                parents[following] = (side + 2) % 4
                children[tile][side] = _CLOCK_AXES, following
        parents[root] = 2
        if len(ends) > 3:
            occupied = {tile for bp, _, offset in components.values() for platform in bp['BP']['Entries']
                        for tile in footprint(platform, offset)}
            for name, (tile, _, _) in ends.items():
                if name not in ('gen', 'snapshot', 'verify'):
                    _extend_clock_tree(tile, parents, children, occupied)
    names = {tile: f'clock{i}' for i, tile in enumerate(parents)}
    external: dict[str, str] = {signal: names[root] for signal in _CLOCKS}
    if factory_edge:
        external.update({f'verify_{signal}': names[verify] for signal in _CLOCKS})
    controls = {'snapshot': (('hold', 'hold', 3),), 'verify': (('start', 'start', 1),)}
    controls.update(extra_controls or {})
    tile, side, _, _ = _end(components['gen'], 'inputs', 'run')
    if _shift(tile, side) == gen:
        controls['gen'] = (('run', 'run', 0),)
    for name, (tile, side, axes) in ends.items():
        children[tile][side] = axes, name
    boards = dict(components)
    control_links = []
    for tile, side in parents.items():
        exits = children[tile]
        control = []
        for _, target in exits.values():
            for signal, alias, outside in controls.get(target, ()):
                _, _, axis, layer = _end(components[target], 'inputs', signal)
                control.append((alias, outside, ends[target][1], axis, layer))
                external[alias] = names[tile]
                control_links.append((names[tile], f'{alias}_joined', target, signal))
        boards[names[tile]] = (*_clock_board(side, tuple((d, axes) for d, (axes, _) in exits.items()), tuple(control)), tile)
    links = [(names[tile], f'{signal}_{side}', names.get(target, target), signal)
             for tile, exits in children.items() for side, (_, target) in exits.items() for signal in _CLOCKS]
    if factory_edge:
        bp, report, offset = boards[names[verify]]
        inputs = {f'verify_{name}' if name in _CLOCKS else name: point for name, point in report['inputs'].items()}
        boards[names[verify]] = bp, report | {'inputs': inputs}, offset
    links.extend(control_links)
    return join_components(boards, links, check_public=extra_controls is None), external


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
