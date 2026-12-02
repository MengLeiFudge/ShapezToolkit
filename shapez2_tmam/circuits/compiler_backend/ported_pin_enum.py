"""四列 Pin 候选共享一次查表，按旧槽序逐项确认。"""

import argparse
from graphlib import TopologicalSorter
from pathlib import Path

from ...mari.blueprint import Wiring
from ..circuit import Circuit, Literal, Ref
from ..corner_program import CornerProgram
from . import _write_blueprint
from ._signal_graph import strong_components
from .ported_assembly import _wire_corridor
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _gate, _lt, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import wire_in_place
from .ported_floor_wires import orient
from .ported_kg_support import _board
from .ported_layout import Notch, _Netlist, _layout
from .ported_pin_catalog import build_table, build_unpack, peel_model, tag_word
from .ported_replay import BatchReplay
from .ported_s_counter import _BANK as _PHASE_FIELDS, _bank, _phase_controls

_COLUMNS = range(4)
_BANK = _PHASE_FIELDS[1:]
_READY, _END, _STAGED = map(Literal, (8, 9, 10))
_ZERO, _ONE, _NONE = Literal(0), Literal(1), Literal(None)
_PAD = tuple((8 + i % 4, i // 4) for i in range(12))
_LANES = ((3, 0), (6, 1), (9, 0), (12, 2))


def _choice(c, choices):
    branches = tuple(_gate(c, 'If', value, valid) for value, valid in choices)
    c.aliases.append(branches)
    return branches[0]


def _place(model, *, width=1, inputs=None, outputs=None, control=False, stride=2, front=2, lanes=_LANES,
           aligned=False, separate=True):
    if control:
        model.feedback_nets = frozenset(model.live)
    model.lane_nets = tuple(model.outputs.values())[:len(lanes)] if separate else ()
    ins = dict(zip(model.inputs, _PAD)) if inputs is None else inputs
    outs = dict(zip(model.outputs, reversed(_PAD))) if outputs is None else outputs
    left = {n: pos if isinstance(pos, Notch) else Notch(2, pos[0], pos[1], 'W') for n, pos in ins.items()}
    right = {n: pos if isinstance(pos, Notch) else Notch(20 * width - 3, pos[0], pos[1], 'E') for n, pos in outs.items()}
    units = model.feedback_units or model.units()
    profiles = ((stride, front, aligned, lanes),
                (2, 3, False, ((4, 0), (8, 1), (11, 2), (13, 0))),
                (1, 2, False, ((4, 0), (8, 1), (11, 2), (13, 0))),
                (3, 4, True, ((4, 2), (6, 1), (10, 0), (11, 2))),
                (4, 4, False, ((4, 2), (6, 1), (10, 0), (11, 2))))
    failure = ''
    for stride, front, aligned, lanes in dict.fromkeys(profiles):
        try:
            return _board(*_layout(model, units, f'Foundation_1x{width}', 0, stride, lanes, left, right,
                                   front=front, align_columns=aligned, route_budget=850))
        except ValueError as error:
            failure = str(error)
    raise ValueError(f'{tuple(model.inputs)} → {tuple(model.outputs)}：{failure}')


def _register(names, *, read_stamp=False):
    c = Circuit()
    p = _inputs(c, (*_BANK, *(f'data_{f}' for f in names), *(f'{bank}_{f}' for f in names for bank in ('a', 'b'))))
    out, links = {}, {}
    for name in names:
        _bank(c, p | {'reset': _ZERO}, out, links, name, _NONE, p[f'data_{name}'])
        out[name] = out[f'held_{name}']
    if read_stamp:
        valid, address, *_ = names
        out['frame_valid'] = _gate(c, 'And', out[valid], _eq(c, p[f'data_{address}'], out[address]))
    return _Netlist.from_circuit(c, p, out, feedback=links)


def _column_register():
    c = Circuit()
    names = ('col', 'rank')
    p = _inputs(c, (*_BANK, 'write', 'data_col', 'data_rank', *(f'{bank}_{f}' for f in names for bank in ('a', 'b'))))
    out, links = {}, {}
    for name in names:
        update = _choose(c, p['write'], p[f'data_{name}'], p[f'a_{name}'])
        _bank(c, p | {'reset': _ZERO}, out, links, name, _NONE, update)
        out[name] = out[f'held_{name}']
    return _Netlist.from_circuit(c, p, out, feedback=links)


def _request(q, first, last):
    def read(c, p):
        n = CornerProgram(c)
        load, seek = (_eq(c, p['pc'], Literal(value)) for value in (q, q + 4))
        if q == 0:
            load = n.or_(load, _eq(c, p['pc'], _NONE))
        active = n.or_(load, seek)
        word: list[tuple[Ref | Literal, Ref | Literal]] = [(p['target'], active)]
        rank: list[tuple[Ref | Literal, Ref | Literal]] = [(_ZERO, load), (p['next'], seek)]
        if not first:
            word.append((p['query_word'], _ONE))
            rank.append((p['query_rank'], _ONE))
        selected = _choice(c, word)
        address = _choice(c, rank)
        return {'query_word': tag_word(c, selected, address) if last else selected, 'query_rank': address,
                'write': n.and_(p['found'], active)} | ({} if last else {'pc': p['pc'], 'found': p['found']})
    return _model(('pc', 'found', 'target', 'next') + (() if first else ('query_word', 'query_rank')), read)


def _next_steps():
    def read(c, p):
        n = CornerProgram(c)
        pc = p['pc']
        seeks = tuple(_eq(c, pc, Literal(q + 4)) for q in _COLUMNS)
        success = [(Literal(q + 1) if q < 3 else _STAGED,
                    n.or_(_eq(c, pc, _NONE if q == 0 else Literal(q)), seek)) for q, seek in enumerate(seeks)]
        failure = [(_END, n.or_(_eq(c, pc, _NONE), _lt(c, pc, Literal(5))))]
        failure.extend((Literal(q + 3), seeks[q]) for q in range(1, 4))
        return {'success': _choice(c, success), 'failure': _choice(c, failure)}
    return _model(('pc',), read)


def _decide():
    def read(c, p):
        n = CornerProgram(c)
        pc, advance = p['pc'], p['advance']
        ready = _eq(c, pc, _READY)
        stopped = _eq(c, pc, _END)
        armed = n.or_(p['ack'], _eq(c, p['ack'], _NONE))
        ack = n.and_(ready, armed, advance)
        inspect = n.or_(_eq(c, pc, _NONE), _lt(c, pc, _READY))
        next_pc = _choice(c, ((p['success'], n.and_(inspect, p['found'])),
                              (p['failure'], n.and_(inspect, n.not_(p['found']))),
                              (Literal(7), ack), (_READY, n.and_(ready, n.not_(ack))),
                              (_READY, _eq(c, pc, _STAGED)), (_END, stopped)))
        rearm = n.or_(n.not_(advance), n.and_(armed, n.not_(ack)))
        return {'pc': next_pc, 'ack': rearm, 'ready': ready, 'exhausted': stopped, 'pc_out': pc}
    return _model(('pc', 'ack', 'advance', 'success', 'failure', 'found'), read)



def _overlap_controls(c, p):
    n = CornerProgram(c)
    p0, p1, p2, armed = (p[name] for name in _BITS)
    active = n.and_(p['enable'], armed)
    old = _phase_controls(c, p)
    # 装载后保留一相重叠，使反馈接住新值再断外部输入。
    a_write = n.and_(p2, n.not_(p1), p0)
    b_write = n.and_(n.not_(p2), p1, n.not_(p0))
    return {'a_load': old['a_load'], 'b_load': old['b_load'],
            'a_keep': n.and_(active, n.not_(a_write)), 'b_keep': n.and_(active, n.not_(b_write))}


def _synchronous_overlap(c, p):
    """保持相位由 armed 驱动，停用只在 B 组装载相清空。"""
    n = CornerProgram(c)
    p0, p1, p2, armed = (p[name] for name in _BITS)
    a_write = n.and_(p2, n.not_(p1), p0)
    b_write = n.and_(n.not_(p2), p1, n.not_(p0))
    return {'a_load': n.and_(armed, p2, _gate(c, 'XOr', p0, p1)),
            'b_load': n.and_(armed, n.not_(p2), p1, p['enable']),
            'a_keep': n.and_(armed, n.not_(a_write)),
            'b_keep': n.and_(armed, n.not_(b_write))}


def _components(*, synchronous=False):
    parts = {'table': (*build_table(), (2, 1)), 'unpack': (*build_unpack(), (7, 5))}
    peel_ports = {'page': (8, 0), 'rank': (9, 0), 'selected': (10, 0), 'next': (11, 1)}
    for i in range(5):
        model = peel_model(i, first=i == 0, last=i == 4)
        outputs = {name: peel_ports[name] for name in model.outputs}
        if i == 4:
            outputs['selected'] = (8, 0)
        piece = _place(model, inputs={name: peel_ports[name] for name in model.inputs}, outputs=outputs)
        parts[f'peel{i}'] = (*piece, (2 + i, 5))
    clock_pins = dict(zip(_BANK, _PAD))
    phase_pins = dict(zip((*_BITS, 'enable'), (Notch(8 + i % 4, 2, i // 4, 'N') for i in range(5))))

    def clock(c, p):
        decode = _synchronous_overlap if synchronous else _overlap_controls
        fields = decode(c, p)
        return fields | {f'column_{name}': value for name, value in fields.items()}

    clocks = clock_pins | {f'column_{name}': Notch(2, y, z, 'W') for name, (y, z) in clock_pins.items()}
    stride, front = (1, 1) if synchronous else (2, 2)
    if synchronous:
        phase_pins['enable'] = Notch(10, 2, 1, 'N')
    parts['phases'] = (*_place(_model((*_BITS, 'enable'), clock), width=2, inputs=phase_pins, outputs=clocks,
                               stride=stride, front=front), (1, 0))
    across = {name: Notch(17, y, z, 'E') for name, (y, z) in clock_pins.items()}
    north = {name: Notch(y, 2, z, 'N') for name, (y, z) in clock_pins.items()}
    south = {name: Notch(y, 17, z, 'S') for name, (y, z) in clock_pins.items()}
    for y in range(8):
        rail = _board(*_wire_corridor('Foundation_1x1', {n: n for n in _BANK},
                                      across if y == 0 else north, across if y == 7 else south))
        parts[f'rail{y}'] = (*rail, (0, y))
    state = _register(('pc', 'ack'))
    state.outputs['dispatch'] = state.outputs['pc']
    inputs = clock_pins | {'data_pc': Notch(37, 10, 1, 'E'), 'data_ack': Notch(37, 11, 1, 'E')}
    outputs = {'pc': (8, 1), 'ack': (9, 1), 'dispatch': Notch(28, 17, 0, 'S')}
    parts['state'] = (*_place(state, width=2, control=True, inputs=inputs, outputs=outputs), (3, 0))
    inputs = {'pc': (8, 1), 'ack': (9, 1), 'success': Notch(37, 10, 1, 'E'), 'failure': Notch(37, 9, 1, 'E'),
              'advance': Notch(8, 2, 0, 'N'), 'found': Notch(28, 17, 0, 'S')}
    outputs = {'pc': Notch(2, 10, 1, 'W'), 'ack': Notch(2, 11, 1, 'W'), 'pc_out': (8, 1),
               'ready': Notch(9, 2, 0, 'N'), 'exhausted': Notch(10, 2, 0, 'N')}
    parts['decision'] = (*_place(_decide(), width=2, control=True, inputs=inputs, outputs=outputs), (5, 0))
    outputs = {'success': Notch(2, 10, 1, 'W'), 'failure': Notch(2, 9, 1, 'W')}
    parts['steps'] = (*_place(_next_steps(), width=2, control=True, inputs={'pc': (8, 1)}, outputs=outputs,
                             stride=1, front=7, lanes=((4, 0), (8, 1), (11, 2), (13, 0)), separate=False), (7, 0))
    bus = {'pc': (8, 0), 'found': (9, 0), 'query_word': (10, 0), 'query_rank': (11, 0)}
    reg_in = clock_pins | {'write': Notch(8, 17, 0, 'S'),
                           'data_col': Notch(8, 2, 0, 'N'), 'data_rank': Notch(9, 2, 0, 'N')}
    reg_out = {'col': Notch(28, 2, 0, 'N'), 'rank': Notch(9, 17, 0, 'S')}
    registers = []
    for last in (False, True):
        reg_model = _column_register()
        if not last:
            reg_model.outputs.update({name: reg_model.inputs[name] for name in _BANK})
        registers.append(_place(reg_model, width=2, control=True, inputs=reg_in,
                                outputs=reg_out | ({} if last else clock_pins)))
    for q in _COLUMNS:
        bp, ports = registers[q == 3]
        parts[f'reg{q}'] = (bp, {side: values.copy() for side, values in ports.items()}, (1 + q * 2, 7))
        model = _request(q, q == 0, q == 3)
        pins = bus | {'target': Notch(9, 17, 0, 'S'), 'next': Notch(9, 2, 0, 'N'), 'write': Notch(8, 2, 0, 'N')}
        piece = _place(model, width=2, control=True, inputs={name: pins[name] for name in model.inputs},
                       outputs={name: pins[name] for name in model.outputs})
        parts[f'read{q}'] = (*piece, (1 + q * 2, 8))
    return parts


def _wires():
    wires = {}

    def connect(source, port, *targets):
        wires.setdefault((source, port), []).extend(targets)

    connect('read3', 'query_word', ('table', 'word'))
    connect('table', 'page', ('peel0', 'page'))
    connect('read3', 'query_rank', ('peel0', 'rank'))
    for i in range(4):
        for port in ('page', 'rank', 'selected', 'next'):
            connect(f'peel{i}', port, (f'peel{i+1}', port))
    connect('peel4', 'selected', ('unpack', 'selected'))
    connect('unpack', 'found', ('decision', 'found'), ('read0', 'found'))
    connect('state', 'pc', ('decision', 'pc'))
    connect('state', 'dispatch', ('read0', 'pc'))
    connect('decision', 'pc_out', ('steps', 'pc'))
    connect('state', 'ack', ('decision', 'ack'))
    for name in ('pc', 'ack'):
        connect('decision', name, ('state', f'data_{name}'))
    for branch in ('success', 'failure'):
        connect('steps', branch, ('decision', branch))
    for sig in _BANK:
        connect('phases', sig, ('state', sig))
        connect('phases', f'column_{sig}', ('rail0', sig))
        for y in range(7):
            connect(f'rail{y}', sig, (f'rail{y+1}', sig))
        connect('rail7', sig, ('reg0', sig))
        for q in range(3):
            connect(f'reg{q}', sig, (f'reg{q+1}', sig))
    for q in _COLUMNS:
        r, w = f'reg{q}', f'read{q}'
        connect(w, 'write', (r, 'write'))
        connect(r, 'rank', (w, 'next'))
        connect('unpack', 'col', (r, 'data_col'))
        connect('peel4', 'next', (r, 'data_rank'))
        if q:
            for field in ('pc', 'found', 'query_word', 'query_rank'):
                connect(f'read{q-1}', field, (w, field))
    return wires


def _timing(bp, report, *, trace=False):
    replay = BatchReplay(bp, report)
    cuts = {replay.outputs[name] for name in report['observe']}
    graph = {node: parents - cuts for node, parents in replay.dependencies.items()}
    groups = strong_components(graph)
    owner = {node: i for i, group in enumerate(groups) for node in group}
    dependencies = {i: {owner[parent] for node in group for parent in graph[node] if owner[parent] != i}
                    for i, group in enumerate(groups)}
    depths = {}
    for i in TopologicalSorter(dependencies).static_order():
        depths[i] = len(groups[i]) + max((depths[p] for p in dependencies[i]), default=0)
    depth = max(depths.values()) + 2
    # 最慢逆序节点最多等待两批四刻。按三个相位覆盖整链，另预留至少 128 刻。
    phase = (8 * depth + 128 + 29) // 30 * 10
    wiring = Wiring(bp['BP'])
    local = [node for group in groups if len(group) > 1 for node in group
             if node in wiring.short_ports and wiring.sites[node][0] == wiring.sites[wiring.short_ports[node]][0]]
    if local:
        raise ValueError(f'局部状态环仍有 {len(local)} 对板内飞线')
    result: dict = dict(phase_sequence=list(range(8)), pins=list(_BITS), reset_cycles=1, phase_ticks=phase,
                        feedback_depth=depth, minimum_margin=3 * phase - 8 * depth, local_feedback_flywires=len(local),
                        local_feedback_components=sorted(len(g) for g in groups if len(g) > 1))
    if trace:
        end = max(depths, key=lambda i: (depths[i], -i))
        chain = [end]
        while dependencies[chain[-1]]:
            chain.append(max(dependencies[chain[-1]], key=lambda i: (depths[i], -i)))
        boards = {board: name for name, indices in report['components'].items() for board in indices}
        offset = len(wiring.entries)

        def describe(nodes):
            native = [node for node in nodes if node < offset]
            if not native:
                native = [driver for node in nodes for driver, _ in wiring.drivers[node - offset] if driver < offset]
            return [{'component': boards.get(wiring.sites[node][0], 'corridor'),
                     'site': wiring.sites[node], 'kind': wiring.entries[node][1]['T']} for node in sorted(set(native))]

        starts = sorted({name for name, node in replay.outputs.items()
                         if any(node in replay.dependencies[n] for n in groups[chain[-1]])})
        sections = []
        for i in reversed(chain):
            sites = describe(groups[i])
            label = '+'.join(sorted({site['component'] for site in sites})) or 'net'
            if sections and sections[-1]['component'] == label:
                sections[-1]['nodes'] += len(groups[i])
            else:
                sections.append({'component': label, 'nodes': len(groups[i])})
        result['critical_chain'] = dict(start_cuts=starts, start=describe(groups[chain[-1]]),
                                        end=describe(groups[chain[0]]), sections=sections)
    return result


def column_register_sites(bp, report):
    """在四列 A 组实际回授汇合线上标出采样切点。"""
    wiring = Wiring(bp['BP'])
    replay = BatchReplay(bp, report)
    offset = len(wiring.entries)
    result = {}
    for q in _COLUMNS:
        name = f'col{q}'
        node = replay.outputs[name]
        while replay.nodes[node][0] == 'merge' and len(replay.dependencies[node]) == 1:
            (node,) = replay.dependencies[node]
        drivers = replay.dependencies[node]
        if node < offset or len(drivers) != 3 or any(replay.nodes[i][0] != 'if' for i in drivers):
            raise ValueError(f'四列寄存器 {name} 未接到 A 组汇合线')
        net = node - offset
        index = next(i for i, (_, _, pins) in wiring.pins.items() if any(wiring._find(pin) == net for pin in pins))
        result[f'column_register{q}'] = wiring.entries[index]
    return result


def build(*, synchronous=False):
    """导出四列共享查询器及外接八相位时钟接口。"""
    parts = _components(synchronous=synchronous)
    for q in _COLUMNS:
        report = parts[f'read{q}'][1]
        report['inputs'][f'word{q}'] = report['inputs'].pop('target')
        report = parts[f'reg{q}'][1]
        report['outputs'][f'col{q}'] = report['outputs'].pop('col')
        report['observe'] = {f'rank{q}': report['outputs']['rank']}
    for name in ('pc', 'ack', 'dispatch'):
        parts['state'][1].setdefault('observe', {})[name] = parts['state'][1]['outputs'][name]
    bp, report = wire_in_place(parts, _wires(), {}, (-2, -1, 11, 11), blank_cost=3)
    report.update(component='pin-column-sample-wired', clock=_timing(bp, report))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='生成有线四列 Pin 候选枚举器')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
