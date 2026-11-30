"""在同一岛层执行六槽配方的一笔虚拟加工。"""

import argparse
from pathlib import Path

from ..circuit import Literal
from ..corner_program import CornerProgram
from ..factory_assembly.recipe import BASE, BINARY, CRYSTAL, OPCODES
from ..operation_core import physical_results
from ..recipe_processor import _base_valid
from . import _write_blueprint
from .ported_closure_logic import _eq, _gate, _lt, _model
from .ported_floor_overlay import trim_unused_wires, wire_in_place
from .ported_layout import Notch
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice, _place
from .ported_replay import BatchReplay
from .ported_tail_frame_store import _qualify_public
from .virtual_recipe_step import _COLOR_SIGNALS, _FIELDS, _SLOT_NAMES


_ADDRESS = ('a', 'b', 'destination')
_SELECTED = ('first', 'second', 'current')
_HITS = ('use_a', 'use_b', 'write')
_MODES = ('result', 'consumes_a', 'consumes_b')
_ADDRESS_PADS = dict(zip(_ADDRESS, ((8, 0), (9, 0), (10, 0)), strict=True))
_READ_PADS = dict(zip(_SELECTED, ((8, 1), (9, 1), (10, 1)), strict=True))
_MODE_PADS = dict(zip(_MODES, ((8, 0), (9, 0), (10, 0)), strict=True))


def _slot_read(index):
    def read(c, p):
        hits = {name: _eq(c, p[key], Literal(index)) for name, key in zip(_HITS, _ADDRESS, strict=True)}
        results = {}
        for signal, hit in zip(_SELECTED, hits.values(), strict=True):
            terms = [(p['slot'], hit)]
            if index:
                terms.append((p[signal], _ONE))
            results[signal] = _choice(c, terms)
        return results | {name: p[name] for name in (*_ADDRESS, 'slot')} | hits
    return _model((*_ADDRESS, 'slot', *(_SELECTED if index else ())), read)


def _slot_write(*, last):
    def write(c, p):
        n = CornerProgram(c)
        consumed = n.or_(n.and_(p['consumes_a'], p['use_a']), n.and_(p['consumes_b'], p['use_b']))
        valid = n.not_(_eq(c, p['result'], _NONE))
        keep = n.not_(n.and_(valid, n.or_(consumed, p['write'])))
        answer = _choice(c, ((p['slot'], keep), (p['result'], p['write'])))
        return {'next_slot': answer} | ({} if last else {name: p[name] for name in _MODES})
    return _model((*_MODES, 'slot', *_HITS), write)


def _operation(codes):
    has_binary = any(code in BINARY for code in codes)
    has_crystal = CRYSTAL in codes

    def select(c, p):
        first = p['first']
        values = physical_results(c, first, p.get('second', first), p.get('color', first), 4)
        choices = []
        for code in codes:
            active = _eq(c, p['opcode'], Literal(code))
            if code == CRYSTAL:
                active = _gate(c, 'And', active, p['dye_ok'])
            choices.append((values[code], active))
        return {'part': _choice(c, choices)}
    names = ('opcode', 'first') + (('second',) if has_binary else ()) + (('color', 'dye_ok') if has_crystal else ())
    return _model(names, select)


def _dyes():
    def check(c, p):
        n = CornerProgram(c)
        return {'dye_ok': n.or_(*(_eq(c, p['color'], Literal(code)) for code in _COLOR_SIGNALS)),
                'color': p['color']}
    return _model(('color',), check)


def _base():
    def select(c, p):
        valid = _gate(c, 'And', _eq(c, p['opcode'], Literal(BASE)), _base_valid(c, p['base'], 4))
        return {'part': _gate(c, 'If', p['base'], valid)}
    return _model(('opcode', 'base'), select)


def _guard():
    def check(c, p):
        n = CornerProgram(c)
        binary = n.or_(*(_eq(c, p['opcode'], Literal(code)) for code in BINARY))
        has_a = n.not_(_eq(c, p['opcode'], Literal(BASE)))
        dest = p['destination']
        free = n.or_(_eq(c, p['current'], _NONE), n.and_(has_a, _eq(c, p['a'], dest)),
                     n.and_(binary, _eq(c, p['b'], dest)))
        distinct = n.or_(n.not_(binary), n.not_(_eq(c, p['a'], p['b'])))
        lower = c.add('LogicGateCompare', dest, _ZERO, config='Ag==')
        return {'guard': n.and_(free, distinct, lower, _lt(c, dest, Literal(len(_SLOT_NAMES)))),
                'consumes_a': has_a, 'consumes_b': binary}
    return _model(('opcode', *_ADDRESS, 'current'), check)


def _publish():
    def select(c, p):
        found = _choice(c, ((p[key], _ONE) for key in ('rotation', 'machine', 'supply')))
        result = _gate(c, 'If', found, p['guard'])
        return {'result': result, 'valid': _gate(c, 'Not', _eq(c, result, _NONE))}
    return _model(('rotation', 'machine', 'supply', 'guard'), select)


def _components():
    parts = {}
    for i in range(len(_SLOT_NAMES)):
        reader = _slot_read(i)
        across = {key: Notch(8+j, 17, 0, 'S') for j, key in enumerate(('slot', *_HITS))}
        ins = _ADDRESS_PADS | (_READ_PADS if i else {}) | {'slot': Notch(8, 2, 0, 'N')}
        outs: dict[str, tuple[int, int] | Notch] = _ADDRESS_PADS | _READ_PADS | across
        if i + 1 == len(_SLOT_NAMES):
            outs.update(a=(9, 0), b=(10, 0), destination=(11, 0), current=(8, 1),
                        first=Notch(9, 2, 2, 'N'), second=Notch(10, 2, 2, 'N'))
        parts[f'read{i}'] = (*_place(reader, inputs=ins, outputs=outs, aligned=True, separate=False), (i, 0))
        below = {key: Notch(p.x, 2, p.level, 'N') for key, p in across.items()}
        ins = below | {key: Notch(17, y, level, 'E') for key, (y, level) in _MODE_PADS.items()}
        outs = {'next_slot': Notch(8, 17, 0, 'S')} | ({} if not i else _MODE_PADS)
        parts[f'write{i}'] = (*_place(_slot_write(last=not i), inputs=ins, outputs={
            key: pos if isinstance(pos, Notch) else Notch(2, *pos, 'W') for key, pos in outs.items()},
            aligned=True, separate=False), (i, 1))
    specs = (
        ('rotation', _operation(range(1, 6)), (6, -1), 2),
        ('machine', _operation(range(6, 11)), (6, -2), 2),
        ('dyes', _dyes(), (9, -1), 1),
        ('supply', _base(), (8, 1), 2),
        ('guard', _guard(), (6, 0), 2),
        ('publish', _publish(), (6, 1), 1),
    )
    for name, model, position, width in specs:
        inputs = outputs = None
        if name == 'guard':
            inputs = {'a': (9, 0), 'b': (10, 0), 'destination': (11, 0), 'current': (8, 1),
                      'opcode': Notch(29, 2, 0, 'N')}
        if name == 'dyes':
            inputs = {'color': Notch(8, 2, 0, 'N')}
            outputs = {'color': Notch(2, 8, 1, 'W'), 'dye_ok': Notch(2, 9, 1, 'W')}
        if name == 'supply':
            inputs = {'opcode': Notch(28, 2, 0, 'N'), 'base': Notch(29, 17, 0, 'S')}
            outputs = {'part': Notch(2, 10, 1, 'W')}
        if name == 'publish':
            outputs = {'result': Notch(2, 8, 0, 'W'), 'valid': Notch(8, 17, 0, 'S')}
            inputs = {key: Notch(17, 8+i, 1, 'E') for i, key in enumerate(model.inputs)}
        parts[name] = (*_place(model, width=width, inputs=inputs, outputs=outputs, aligned=True, separate=False),
                       position)
    return parts


def build():
    """导出六槽纯组合单步与可回查的原生接口。"""
    parts = _components()
    last = len(_SLOT_NAMES) - 1
    nets = {}
    for i in range(last + 1):
        for signal in ('slot', *_HITS):
            nets[f'read{i}', signal] = [(f'write{i}', signal)]
        if i < last:
            for signal in (*_ADDRESS, *_SELECTED):
                nets[f'read{i}', signal] = [(f'read{i+1}', signal)]
        if i:
            for signal in _MODES:
                nets[f'write{i}', signal] = [(f'write{i-1}', signal)]
    for signal in (*_ADDRESS, 'current'):
        nets[f'read{last}', signal] = [('guard', signal)]
    nets[f'read{last}', 'first'] = [('rotation', 'first'), ('machine', 'first')]
    nets[f'read{last}', 'second'] = [('machine', 'second')]
    nets[None, 'opcode'] = [(name, 'opcode') for name in ('rotation', 'machine', 'supply', 'guard')]
    for signal in ('color', 'dye_ok'):
        nets['dyes', signal] = [('machine', signal)]
    for name in ('rotation', 'machine', 'supply'):
        nets[name, 'part'] = [('publish', name)]
    nets['guard', 'guard'] = [('publish', 'guard')]
    for key in _MODES[1:]:
        nets['guard', key] = [(f'write{last}', key)]
    nets['publish', 'result'] = [(f'write{last}', 'result')]
    _qualify_public(parts, nets)
    bp, report = wire_in_place(parts, nets, {}, (-1, -2, 10, 2), blank_cost=2,
                               route_attempts=96, check_single_input=True)
    for i, name in enumerate(_SLOT_NAMES):
        report['inputs'][name] = report['inputs'].pop(f'read{i}_slot')
        report['outputs'][f'next_{name}'] = report['outputs'].pop(f'write{i}_next_slot')
    for key in _ADDRESS:
        report['inputs'][key] = report['inputs'].pop(f'read0_{key}')
    for key, part in (('base', 'supply'), ('color', 'dyes')):
        report['inputs'][key] = report['inputs'].pop(f'{part}_{key}')
    report['outputs']['valid'] = report['outputs'].pop('publish_valid')
    bp, report = trim_unused_wires(bp, report)
    report.update(component='virtual-recipe-step-wired', opcodes=OPCODES, packet_fields=_FIELDS,
                  dependency_nodes=BatchReplay(bp, report).combinational_depth())
    return bp, report


def main():
    parser = argparse.ArgumentParser(description='导出有线六槽虚拟配方单步')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
