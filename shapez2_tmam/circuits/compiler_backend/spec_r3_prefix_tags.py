"""把前缀准备拍的互斥状态冻结为单个整数标签。"""

from functools import cache

from ..circuit import Circuit, Literal
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq
from .ported_direct_root import _inputs
from .spec_r3_prefix import _decode_band
from .stream_bus import BusStencil
from .stream_pack import Instance, compile_cell, turn_cell


_TAG_ANCHOR, _TAG_PIN, _TAG_LOOSE, _TAG_LOOSE_MISSING, _TAG_RAISE, _TAG_KEPT_MISSING = range(1, 7)


def encode_tag(n, flags):
    """编码配对准备输出。无追加、抬高或缺下挡时以空信号记录。"""
    loose, missing = flags['loose'], flags['missing']
    cases = (
        (_TAG_ANCHOR, flags['anchor']), (_TAG_PIN, flags['pin']), (_TAG_RAISE, flags['raise']),
        (_TAG_LOOSE, n.and_(loose, n.not_(missing))),
        (_TAG_LOOSE_MISSING, n.and_(loose, missing)),
        (_TAG_KEPT_MISSING, n.and_(n.not_(loose), missing)),
    )
    choices = tuple(n.circuit.add('LogicGateIf', Literal(tag), flag) for tag, flag in cases)
    n.circuit.aliases.append(choices)
    return choices[0]


def decode_tag(n, tag, fields):
    variants = {
        'anchor': (_TAG_ANCHOR,), 'pin': (_TAG_PIN,), 'raise': (_TAG_RAISE,),
        'loose': (_TAG_LOOSE, _TAG_LOOSE_MISSING), 'missing': (_TAG_LOOSE_MISSING, _TAG_KEPT_MISSING),
    }
    eq = {kind: _eq(n.circuit, tag, Literal(kind)) for kind in sorted({v for name in fields for v in variants[name]})}
    return {name: n.or_(*(eq[kind] for kind in variants[name])) for name in fields}


@cache
def tag_encoder(*, feedback_safe=False):
    circuit = Circuit()
    inputs = _inputs(circuit, ('anchor', 'pin', 'raise', 'loose', 'missing'))
    tag = encode_tag(CornerProgram(circuit), inputs)
    return compile_cell(circuit, inputs, {'tag': tag}, size=(15, 9), facing={
        'anchor': (1, 0), 'pin': (2, 1), 'raise': (3, 2), 'loose': (4, 0), 'missing': (6, 1), 'tag': (4, 1),
    }, feedback_safe=feedback_safe)


@cache
def tag_decoder(fields):
    circuit = Circuit()
    inputs = _inputs(circuit, ('tag',))
    outputs = decode_tag(CornerProgram(circuit), inputs['tag'], fields)
    return compile_cell(circuit, inputs, outputs, size=(9, 8) if len(fields) > 2 else (7, 6))


PREP_INPUTS = ('height', 'marker', 'mate_h', 'mate_marker', 'level')


@cache
def _anchor_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('kept', 'anchor', 'mate_loose', 'mate_kept'))
    n = CornerProgram(circuit)
    raised = n.and_(n.not_(inputs['kept']), inputs['anchor'], inputs['mate_loose'], inputs['mate_kept'])
    pending = n.not_(n.or_(raised, inputs['kept']))
    return compile_cell(circuit, inputs, {'raise': raised, 'pending': pending}, size=(11, 8), facing={
        'kept': (5, 1), 'anchor': (3, 1), 'mate_loose': (4, 0, 'N'), 'mate_kept': (7, 2, 'N'),
        'raise': (3, 2), 'pending': (5, 1),
    }, feedback_safe=True)


@cache
def _missing_cell():
    circuit = Circuit()
    inputs = _inputs(circuit, ('loose', 'mate_anchor', 'mate_crystal'))
    n = CornerProgram(circuit)
    missing = n.and_(inputs['loose'], n.not_(n.or_(inputs['mate_anchor'], inputs['mate_crystal'])))
    return compile_cell(circuit, inputs, {'missing': missing}, size=(8, 6), facing={
        'loose': (3, 2, 'S'), 'mate_anchor': (1, 0), 'mate_crystal': (3, 1), 'missing': (2, 1),
    }, feedback_safe=True)


@cache
def _pending_cell():
    circuit = Circuit()
    flags = ('anchor', 'loose', 'pin')
    inputs = _inputs(circuit, (*flags, 'pending'))
    stencil = BusStencil((8, 5))
    pending = inputs['pending']
    outputs = {}
    for z, name in enumerate(flags):
        raw = inputs[name]
        out = circuit.add('LogicGateAnd', raw, pending)
        stencil.gate(circuit, out.node, (2, 2, z))
        stencil.pad(name, raw, (0, 1, z), 2)
        stencil.trace(raw, (0, 1, z), (2, 1, z))
        stencil.board.wire((2, 1, z), raw, 1)
        stencil.trace(pending, (2, 3, z), (5, 3, z))
        stencil.board.wire((2, 3, z), pending, 3)
        stencil.trace(out, (3, 2, z), (7, 2, z))
        stencil.board.wire((3, 2, z), out, 2)
        stencil.pad('next_' + name, out, (7, 2, z), 0)
        outputs['next_' + name] = out
    for z in (0, 1):
        stencil.board.wire((5, 3, z), pending, 0)
    stencil.via(6, 3, 0, 0)
    stencil.trace(pending, (5, 3, 1), (5, 4, 1), (6, 4, 1))
    stencil.board.wire((6, 4, 1), pending, 0)
    stencil.via(7, 4, 1, 0)
    stencil.trace(pending, (6, 4, 2), (5, 4, 2), (5, 3, 2), (7, 3, 2))
    stencil.board.wire((6, 4, 2), pending, 0)
    stencil.pad('pending', pending, (7, 3, 2), 0)
    return stencil.finish(circuit, inputs, outputs)


def prepare_tiles(links, *, page, x, y):
    """本列与搭档同读旧高度，编码这一拍的准备标签。"""
    own_decode = _decode_band(feedback_safe=True, fields=('loose', 'anchor', 'pin', 'kept'))
    mate_decode = _decode_band(feedback_safe=True, fields=('loose', 'anchor', 'crystal', 'kept'))
    own = Instance('prepare_own', own_decode, {name: links[name] for name in ('height', 'marker', 'level')})
    mate = Instance('prepare_mate', turn_cell(mate_decode), {
        'height': links['mate_h'], 'marker': links['mate_marker'], 'level': links['level'],
    })
    anchor = Instance('prepare_anchor', _anchor_cell(), {
        'kept': 'prepare_own.kept', 'anchor': 'prepare_own.anchor',
        'mate_loose': 'prepare_mate.loose', 'mate_kept': 'prepare_mate.kept',
    })
    missing = Instance('prepare_missing', _missing_cell(), {
        'loose': 'prepare_own.loose', 'mate_anchor': 'prepare_mate.anchor', 'mate_crystal': 'prepare_mate.crystal',
    })
    flags = ('anchor', 'pin', 'loose')
    pending = Instance('prepare_pending', _pending_cell(),
                       {name: f'prepare_own.{name}' for name in flags} | {'pending': 'prepare_anchor.pending'})
    encoder = Instance('prepare_encode', tag_encoder(feedback_safe=True), {
        **{name: f'prepare_pending.next_{name}' for name in flags},
        'raise': 'prepare_anchor.raise', 'missing': 'prepare_missing.missing',
    })
    return ((own, page, x, y + 8), (mate, page, x + 14, y), (anchor, page, x + 14, y + 9),
            (missing, page, x + 27, y + 1), (pending, page, x + 28, y + 11), (encoder, page, x + 39, y + 7))


@cache
def mate_height_cell():
    """环首右邻为槽 1，左邻为槽 3；搭档由切向和访问奇偶决定。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('right', 'left', 'use_left'))
    value = _choose(circuit, inputs['use_left'], inputs['left'], inputs['right'])
    return compile_cell(circuit, inputs, {'height': value}, size=(7, 7), feedback_safe=True)
