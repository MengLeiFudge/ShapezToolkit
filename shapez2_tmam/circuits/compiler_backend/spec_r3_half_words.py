"""保留原层的双列材料词稳定性判定。"""

from functools import cache

from ...synthesis.physics import Rules
from ..circuit import Circuit, Ref, constant
from .ported_direct_root import _inputs
from .stream_bus import BusStencil
from .stream_pack import Instance, compile_cell, turn_cell

_DEPTH = 5


def _peel(circuit, word):
    rows = []
    for _ in range(_DEPTH - 1):
        word = circuit.add('VirtualUnstacker', word)
        rows.append(Ref(word.node, 1))
    return (word, *reversed(rows))


def peel_word_cell():
    """一条材料词横穿四个拆层器，五枚标记按原层位置向北出线。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('word',))
    stencil = BusStencil((6, 3))
    stencil.pad('word', inputs['word'], (0, 2, 0), 2)
    stencil.board.wire((0, 2, 0), inputs['word'], 0)
    rows = _peel(circuit, inputs['word'])
    outputs = {f'layer{z}': marker for z, marker in enumerate(rows)}
    for z, marker in enumerate(rows):
        x = 5 - z
        if z:
            stencil.gate(circuit, marker.node, (x, 2, 0))
            stencil.board.wire((x, 1, 0), marker, 1)
        else:
            stencil.board.wire((x, 2, 0), marker, 2)
            stencil.trace(marker, (x, 2, 0), (x, 1, 0))
        stencil.trace(marker, (x, 1, 0), (x, 0, 0))
        stencil.pad(f'layer{z}', marker, (x, 0, 0), 3)
    return stencil.finish(circuit, inputs, outputs)


_CONTACTS = ('nonpin', 'link', 'base', 'anchor')


@cache
def _contact_cell(*, last=False):
    circuit = Circuit()
    inputs = _inputs(circuit, ('upper', 'lower'))
    parse = Rules(4, 5).parse
    tags = {name: circuit.add('ConstantSignal', config=constant(parse(tag + '------')))
            for name, tag in (('empty', 'Cu'), ('pin', 'Su'), ('crystal', 'Wu'))}

    def role(which, kind):
        return circuit.add('LogicGateCompare', inputs[which], tags[kind], config='AQ==')

    upper_pin = role('upper', 'pin')
    upper_special = circuit.add('LogicGateOr', upper_pin, role('upper', 'empty'))
    nonpin = circuit.add('LogicGateNot', upper_special)
    lower_empty = role('lower', 'empty')
    def base():
        return circuit.add('LogicGateAnd', nonpin, circuit.add('LogicGateNot', lower_empty))

    def link():
        return circuit.add('LogicGateAnd', role('upper', 'crystal'), role('lower', 'crystal'))

    if last:
        outputs = {'nonpin': nonpin, 'base': base(), 'link': link()}
    else:
        outputs = {'nonpin': nonpin, 'link': link(), 'base': base()}
    if not last:
        outputs['anchor'] = circuit.add('LogicGateAnd', nonpin, role('lower', 'pin'))
    return compile_cell(circuit, inputs, outputs, size=(12, 8) if last else (11, 8))


@cache
def _merge_cell(*, first, last):
    circuit = Circuit()
    state = () if first else ('was_anchored', 'was_failed')
    contacts = _CONTACTS[:-1] if last else _CONTACTS
    inputs = _inputs(circuit, (*contacts, *(f'other_{name}' for name in contacts), *state))
    outputs = {}
    stencil = BusStencil((3, 6))
    for i, name in enumerate(contacts):
        row, z = 1 + 3 * (i // 3), i % 3
        left, right = inputs[name], inputs[f'other_{name}']
        out = outputs[name] = circuit.add('LogicGateOr', left, right)
        stencil.gate(circuit, out.node, (1, row, z))
        for pad, signal, col, toward in ((name, left, row - 1, 1), (f'other_{name}', right, row + 1, 3)):
            stencil.pad(pad, signal, (0, col, z), 2)
            stencil.trace(signal, (0, col, z), (1, col, z))
            stencil.board.wire((1, col, z), signal, toward)
        stencil.board.wire((2, row, z), out, 2)
        stencil.pad(name + '_out', out, (2, row, z), 0)
    for row, name in enumerate(state, 4):
        signal = outputs[name] = inputs[name]
        stencil.pad(name, signal, (0, row, 2), 2)
        stencil.trace(signal, (0, row, 2), (2, row, 2))
        stencil.pad(name + '_out', signal, (2, row, 2), 0)
    return stencil.finish(circuit, inputs, {name + '_out': ref for name, ref in outputs.items()})


@cache
def _fold_cell(*, first, last):
    circuit = Circuit()
    # 两列同行合并，沿晶体连续组向下携带支撑。离开晶体组时才检查组底。
    contacts = _CONTACTS[:-1] if last else _CONTACTS
    inputs = _inputs(circuit, (*contacts, *(() if first else ('was_anchored', 'was_failed'))))
    nonpin, link, base = (inputs[name] for name in contacts[:3])
    supported = base if first else circuit.add('LogicGateOr', base, inputs['was_anchored'])
    sealed = circuit.add('LogicGateOr', supported, link)
    # 两列 A 已排除缺下挡的针。这里只拒绝无支撑的非针组。
    failed = circuit.add('LogicGateAnd', nonpin, circuit.add('LogicGateNot', sealed))
    if not first:
        failed = circuit.add('LogicGateOr', failed, inputs['was_failed'])
    facing = {name: (1 + 3 * (i // 3), i % 3) for i, name in enumerate(contacts)}
    if not first:
        facing.update(was_anchored=(4, 2), was_failed=(5, 2))
    outputs = {'failed': failed}
    facing['failed'] = (5, 2)
    if not last:
        anchor = inputs['anchor']
        carry = anchor if first else circuit.add('LogicGateOr', anchor, inputs['was_anchored'])
        outputs['anchored'] = circuit.add('LogicGateAnd', link, carry)
        facing['anchored'] = (4, 2)
    return compile_cell(circuit, inputs, outputs, size=(9, 10), facing=facing)


@cache
def _result_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('first_a', 'second_a', 'failed'))
    columns_a = circuit.add('LogicGateAnd', inputs['first_a'], inputs['second_a'])
    stable = circuit.add('LogicGateNot', inputs['failed'])
    return compile_cell(circuit, inputs, {'half_a': circuit.add('LogicGateAnd', columns_a, stable)}, size=(5, 5))


def half_word_tiles(first, second, first_a, second_a, *, page):
    """分拆材料词与四道层间支撑判定。接地原层的剩余连通组由地基支撑。"""
    peel = peel_word_cell()
    contact = _contact_cell()
    last_contact = turn_cell(_contact_cell(last=True))
    tiles = [(Instance(f'half_word{q}', peel if q else turn_cell(peel), {'word': word}), page, 64, 3 + 26 * q)
             for q, word in enumerate((first, second))]
    for i, z in enumerate(range(_DEPTH - 1, 0, -1)):
        x = 1 + 14 * i
        names = tuple(f'half_contact{q}_{z}' for q in range(2))
        last = z == 1
        contact_cell = last_contact if last else contact
        contacts = _CONTACTS[:-1] if last else _CONTACTS
        for q, name in enumerate(names):
            ports = {'upper': f'half_word{q}.layer{z}', 'lower': f'half_word{q}.layer{z - 1}'}
            tiles.append((Instance(name, contact_cell, ports), page, x, 2 + 21 * q))
        pins = {name: f'{names[0]}.{name}' for name in contacts}
        pins.update({f'other_{name}': f'{names[1]}.{name}' for name in contacts})
        merged = f'half_merge{z}'
        if i:
            pins.update(was_anchored=f'half_fold{z + 1}.anchored', was_failed=f'half_fold{z + 1}.failed')
        merge = _merge_cell(first=i == 0, last=last)
        tiles.append((Instance(merged, merge, pins), page, x + 9, 13))
        pins = {name.removesuffix('_out'): f'{merged}.{name}' for name in merge.outputs}
        tiles.append((Instance(f'half_fold{z}', _fold_cell(first=i == 0, last=last), pins), page, x + 13, 13))
    result = Instance('word_half_result', _result_cell(),
                      {'first_a': first_a, 'second_a': second_a, 'failed': 'half_fold1.failed'})
    return (*tiles, (result, page, 57, 24))
