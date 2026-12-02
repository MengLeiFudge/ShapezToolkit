"""将原色行和游标保存到共用的两槽有线父帧。"""

import argparse
from pathlib import Path

from ...mari.blueprint import Wiring
from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from . import _write_blueprint
from .ported_auto_scan import _BITS
from .ported_closure_logic import _choose, _eq, _gate, _lt, _model
from .ported_direct_root import _inputs
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_floor_wires import orient
from .ported_layout import Notch, _Netlist
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _overlap_controls, _place, _synchronous_overlap, _timing
from .ported_s_counter import _bank


_DEPTHS = range(2)
_LAST_DEPTH = _DEPTHS[-1]
_ROWS = range(5)
TARGET_ROWS = tuple(f'target_row{z}' for z in _ROWS)
PUSHED_ROWS = tuple(f'pushed_row{z}' for z in _ROWS)
CURSORS = {
    's_match': tuple(f's_count{q}' for q in range(4)),
    'slots_match': tuple(f'col{q}' for q in range(4)),
    'cap_match': ('mask', *(f'member{q}' for q in range(4))),
}
_CLOCKS = ('a_keep', 'a_load', 'b_keep', 'b_load')
_BUS = dict(zip((*_CLOCKS, 'write', 'select'), ((8, 0), (9, 0), (10, 0), (11, 0),
                                              (8, 1), (9, 1)), strict=True))
_VALID_BUS: dict[str, tuple[int, int] | Notch] = {
    name: site for name, site in zip((*_CLOCKS, 'write', 'read_depth'), _BUS.values(), strict=True)
}


def _write_address():
    def decode(c, p):
        n = CornerProgram(c)

        def valid(addr):
            return n.or_(*(_eq(c, addr, Literal(d)) for d in _DEPTHS))

        write, read = p['write_depth'], p['read_depth']
        capture = n.and_(_eq(c, p['capture'], _ONE), valid(write))
        return {'write': _gate(c, 'If', write, capture), 'read': _gate(c, 'If', read, valid(read))}
    return _model(('capture', 'write_depth', 'read_depth'), decode)


def _valid_slot(depth):
    c = Circuit()
    names = (*_VALID_BUS, 'a_valid', 'b_valid') + (('earlier',) if depth else ())
    p = _inputs(c, names)
    n = CornerProgram(c)
    address = Literal(depth)
    # 同一时钟边沿写入选中帧，并撤销更深帧。
    stays = n.or_(_eq(c, p['write'], _NONE), _lt(c, address, p['write']))
    value = _choose(c, stays, p['a_valid'], _eq(c, p['write'], address))
    out, feedback = {}, {}
    _bank(c, p | {'reset': _ZERO}, out, feedback, 'valid', _NONE, value)
    valid = _eq(c, out['held_valid'], _ONE)
    selected = n.and_(valid, _eq(c, p['read_depth'], address))
    selection = _choose(c, selected, address, p['earlier']) if depth else _gate(c, 'If', address, selected)
    out.update(valid=valid, select=selection)
    if depth == _LAST_DEPTH:
        out['frame_valid'] = n.not_(_eq(c, selection, _NONE))
    model = _Netlist.from_circuit(c, p, out, feedback=feedback)
    model.outputs.update({f'forward_{name}': model.inputs[name] for name in _VALID_BUS
                          if depth != _LAST_DEPTH or name != 'read_depth'})
    return model



def _field(depth, compare):
    c = Circuit()
    names = (*_BUS, 'incoming', 'memory', 'pending')
    if depth:
        names += ('earlier',)
    if compare:
        names += ('prior',)
    p = _inputs(c, names)
    n = CornerProgram(c)
    addr = Literal(depth)
    write = _eq(c, p['write'], addr)
    memory = _choice(c, ((p['memory'], p['a_keep']), (p['pending'], p['a_load'])))
    pending = _choice(c, ((p['pending'], p['b_keep']), (p['incoming'], n.and_(p['b_load'], write)),
                          (p['memory'], n.and_(p['b_load'], n.not_(write)))))
    select = _eq(c, p['select'], addr)
    value = _choose(c, select, memory, p['earlier']) if depth else _gate(c, 'If', memory, select)
    out = {'selected': value, 'memory': memory, 'pending': pending}
    if depth != _LAST_DEPTH:
        out['incoming'] = p['incoming']
    if compare:
        out['match'] = n.and_(p['prior'], _eq(c, value, p['incoming'])) if depth == _LAST_DEPTH else p['prior']
    model = _Netlist.from_circuit(c, p, out, feedback={'memory': 'memory', 'pending': 'pending'})
    model.outputs.update({f'forward_{name}': model.inputs[name] for name in _BUS})
    return model


def _field_board(depth, compare, *, terminal=False, split_edges=False, rotation=0):
    ins = _BUS | {'incoming': (10, 1) if depth else Notch(8, 2, 1, 'N')}
    outs: dict[str, tuple[int, int] | Notch] = {f'forward_{name}': site for name, site in _BUS.items()}
    outs['selected'] = Notch(9, 2, 1, 'N') if depth == _LAST_DEPTH else (11, 1)
    if split_edges:
        # 蛇形布板的回程行旋转 180°，读写仍朝物理上的相反两边。
        if depth == 0 and rotation:
            ins['incoming'] = Notch(8, 17, 1, 'S')
        if depth == _LAST_DEPTH and not rotation:
            outs['selected'] = Notch(9, 17, 1, 'S')
    if depth:
        ins['earlier'] = (11, 1)
    if depth != _LAST_DEPTH:
        outs['incoming'] = (10, 1)
    if compare:
        ins['prior'] = (8, 2)
        outs['match'] = Notch(10, 2, 1, 'N') if terminal else (8, 2)
    return _place(_field(depth, compare), inputs=ins, outputs=outs, control=True, separate=False,
                  stride=2, front=3, aligned=True)


def _slot(field, depth):
    return f'{field}_{depth}'


def _components(*, synchronous=False, split_edges=False):
    clock = _synchronous_overlap if synchronous else _overlap_controls
    kinds = ((False, False), (True, False), (True, True))
    rotations = (0, 2) if split_edges else (0,)
    boards = {(d, compare, end, rotation): _field_board(d, compare, terminal=end and d == _LAST_DEPTH,
                                                       split_edges=split_edges, rotation=rotation)
              for compare, end in kinds for d in _DEPTHS for rotation in rotations}
    last = {fields[-1] for fields in CURSORS.values()}
    rows = (TARGET_ROWS, PUSHED_ROWS, CURSORS['s_match'] + CURSORS['slots_match'][:2],
            CURSORS['slots_match'][2:] + CURSORS['cap_match'])
    clock_inputs = ({name: (8 + i, 0) for i, name in enumerate(_BITS)} |
                    {'enable': Notch(8, 2, 0, 'N')}) if synchronous else None
    parts = {
        'clock': (*_place(_model((*_BITS, 'enable'), clock), width=2, control=not synchronous,
                          separate=synchronous, inputs=clock_inputs,
                          outputs={name: _BUS[name] for name in _CLOCKS}), (-4, 0)),
        'write': (*_place(_write_address(), control=True), (-4, 2)),
    }
    for d in _DEPTHS:
        ins: dict[str, tuple[int, int] | Notch] = dict(_VALID_BUS)
        if d == 0:
            ins.update(write=Notch(8, 17, 1, 'S'), read_depth=Notch(9, 17, 1, 'S'))
        else:
            ins['earlier'] = (10, 1)
        outs: dict[str, tuple[int, int] | Notch] = {
            'select': (9 if d == _LAST_DEPTH else 10, 1), 'valid': Notch(10, 2, 1, 'N')}

        if d == _LAST_DEPTH:
            outs['frame_valid'] = Notch(8, 17, 2, 'S')
        outs.update({f'forward_{name}': site for name, site in _VALID_BUS.items()
                     if d != _LAST_DEPTH or name != 'read_depth'})
        bp, report = _place(_valid_slot(d), inputs=ins, outputs=outs, control=True, separate=False, aligned=True)
        parts[f'valid{d}'] = bp, report, (-2 + d, 0)
    heights = (0, 2, 4, 6) if split_edges else (0, 1, 3, 4)
    for fields, x0, y, rotation in zip(rows, (0, 0, 0, -2), heights, (0, 2, 0, 2), strict=True):
        names = tuple((field, d) for field in fields for d in _DEPTHS)
        for x, (field, d) in enumerate(names):
            board = boards[d, field not in TARGET_ROWS + PUSHED_ROWS, field in last, rotation if split_edges else 0]
            parts[_slot(field, d)] = *orient(board, rotation), (x0 + (x if not rotation else len(names) - x - 1), y)
    return parts, rows


def _connections(cols):
    valid = tuple(f'valid{d}' for d in _DEPTHS)
    nets = {('write', 'read'): [(valid[0], 'read_depth')],
            ('write', 'write'): [(valid[0], 'write')],
            (valid[-1], 'frame_valid'): [(_slot(fields[0], 0), 'prior') for fields in CURSORS.values()]}
    published = {(valid[-1], 'frame_valid'): 'frame_valid'}
    slots = tuple(_slot(field, d) for row in cols for field in row for d in _DEPTHS)
    for name in _CLOCKS:
        nets['clock', name] = [(valid[0], name)]
    for name in _VALID_BUS:
        for before, after in zip(valid, valid[1:]):
            nets[before, f'forward_{name}'] = [(after, name)]
        if name != 'read_depth':
            nets[valid[-1], f'forward_{name}'] = [(slots[0], name)]
    for before, after in zip(valid, valid[1:]):
        nets[before, 'select'] = [(after, 'earlier')]
    nets[valid[-1], 'select'] = [(slots[0], 'select')]
    for name in _BUS:
        for before, after in zip(slots, slots[1:]):
            nets[before, f'forward_{name}'] = [(after, name)]
    for row in cols:
        for field in row:
            for d in _DEPTHS[:-1]:
                before, after = _slot(field, d), _slot(field, d+1)
                nets[before, 'selected'] = [(after, 'earlier')]
                nets[before, 'incoming'] = [(after, 'incoming')]
                if field not in TARGET_ROWS + PUSHED_ROWS:
                    nets[before, 'match'] = [(after, 'prior')]
    for fields in CURSORS.values():
        for field, after in zip(fields, fields[1:]):
            nets[_slot(field, _LAST_DEPTH), 'match'] = [(_slot(after, 0), 'prior')]
    return nets, published


def _qualify_public(parts, nets):
    matched = {'inputs': {sink for sinks in nets.values() for sink in sinks}, 'outputs': set(nets)}
    for part, (_, report, _) in parts.items():
        for side, connected in matched.items():
            ports = report[side]
            for name in tuple(ports):
                if (part, name) not in connected:
                    ports[f'{part}_{name}'] = ports.pop(name)


def _hide_observed_ports(bp, report, names):
    wiring = Wiring(bp['BP'])
    for name, label in names.items():
        board, port = report['outputs'].pop(name)
        pad = wiring.lookup[board, port['X'], port['Y'], port['L']]
        reader = pad
        while True:
            root = wiring._find(wiring.pins[reader][1][0])
            drivers = wiring.drivers[root]
            if len(drivers) != 1 or drivers[0][0] not in wiring.short_ports:
                break
            reader = wiring.short_ports[drivers[0][0]]
        tap = next((i for i, pins in wiring.pins.items()
                    if any(wiring._find(pin) == root for pin in pins[2])), None)
        if tap is None:
            ((tap, _),) = drivers
        owner, point = wiring.entries[tap]
        report['observe'][label] = owner, {k: point.get(k, 0) for k in ('X', 'Y', 'L', 'R')}
        part = wiring.platforms[board]['B']['Entries']
        part.remove(wiring.entries[pad][1])


def build(*, synchronous=False, split_edges=False):
    """导出两槽读写、有效位和游标直接比对的蓝图。"""
    parts, cols = _components(synchronous=synchronous, split_edges=split_edges)
    nets, published = _connections(cols)
    _qualify_public(parts, nets)
    fold = _slot(PUSHED_ROWS[-1], _LAST_DEPTH)
    first = (*((fold, f'forward_{name}') for name in _BUS),
             ('write', 'write'), ('write', 'read'), (f'valid{_LAST_DEPTH}', 'frame_valid'))
    bounds = (-6, -1, 15, 9) if split_edges else (-5, 0, 13, 6)
    bp, report = wire_in_place(parts, nets, published, bounds, blank_cost=1, route_attempts=96,
                               route_first=first, check_single_input=True)
    for z in _ROWS:
        for field in ('target', 'pushed'):
            name = f'{field}_row{z}'
            report['outputs'][f'parent_{field}{z}'] = report['outputs'].pop(f'{_slot(name, _LAST_DEPTH)}_selected')
    for names in cols:
        for name in names:
            report['inputs'][name] = report['inputs'].pop(f'{_slot(name, 0)}_incoming')
    for bus in _BUS:
        report['outputs'].pop(f'{_slot(cols[-1][-1], _LAST_DEPTH)}_forward_{bus}')
    for name, fields in CURSORS.items():
        report['outputs'][name] = report['outputs'].pop(f'{_slot(fields[-1], _LAST_DEPTH)}_match')
    for d in _DEPTHS:
        name = f'valid{d}'
        report['outputs'][name] = report['outputs'].pop(f'{name}_valid')
    observations = {f'{_slot(field, _LAST_DEPTH)}_selected': f'{field}_stored'
                    for fields in CURSORS.values() for field in fields}
    _hide_observed_ports(bp, report, observations)
    for part, names in (('clock', (*_BITS, 'enable')), ('write', ('capture', 'write_depth', 'read_depth'))):
        for name in names:
            report['inputs'][name] = report['inputs'].pop(f'{part}_{name}')
    bp, report = trim_unused_wires(bp, report)
    report.update(component='tail-frame-store-wired', frames=len(_DEPTHS),
                  clock=_timing(bp, report | {'observe': {}}))
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线两槽父帧及游标存储')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
