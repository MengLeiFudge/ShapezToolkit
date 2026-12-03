"""消费前缀快照，单通道计算当前列的新高度。"""

from functools import cache

from ..circuit import Circuit
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose
from .ported_direct_root import _inputs
from .spec_r3_prefix import _advance_band, _commit_band
from .spec_r3_prefix_tags import tag_decoder
from .stream_pack import Instance, compile_cell


@cache
def _kept():
    circuit = Circuit()
    inputs = _inputs(circuit, ('height', 'level'))
    kept = circuit.add('LogicGateCompare', inputs['height'], inputs['level'], config='Ag==')
    return compile_cell(circuit, inputs, {'value': kept}, size=(5, 5))


def apply_tiles(links, *, page, x, y):
    """按当前列、右列、对列、左列读已冻结的四个准备标签。"""
    fields = (('pin', 'loose', 'raise', 'missing'), ('loose', 'anchor'), ('anchor',), ('loose', 'anchor'))
    tags = tuple(Instance(f'apply_tag{q}', tag_decoder(names), {'tag': links[f'tag{q}']})
                 for q, names in enumerate(fields))
    kept = Instance('apply_kept', _kept(), {name: links[name] for name in ('height', 'level')})
    pins = {name: f'apply_tag0.{name}' for name in ('loose', 'pin')}
    for q, direction in enumerate(('near', 'far', 'other'), start=1):
        pins.update({f'{direction}_{name}': f'apply_tag{q}.{name}' for name in fields[q]})
    advance = Instance('apply_advance', _advance_band(), pins)
    commit = Instance('apply_commit', _commit_band(feedback_safe=True), {
        **{name: links[name] for name in ('level', 'height', 'optional')},
        'kept': 'apply_kept.value', 'raise': 'apply_tag0.raise', 'missing': 'apply_tag0.missing',
        'needed': 'apply_advance.needed',
    })
    sites = ((x + 36, y), (x + 5, y + 9), (x + 18, y + 18), (x + 5, y + 17))
    return (*((tag, page, *site) for tag, site in zip(tags, sites, strict=True)),
            (kept, page, x + 20, y), (advance, page, x + 28, y + 8), (commit, page, x + 50, y + 8))


@cache
def apply_write_cell():
    """只有应用拍扩大高度或记账，种子装载覆盖高度并清空失败位。"""
    circuit = Circuit()
    inputs = _inputs(circuit, ('seed', 'apply', 'seed_height', 'height', 'failed'))
    n = CornerProgram(circuit)
    outputs = {
        'write': n.or_(inputs['seed'], inputs['apply']),
        'height_out': _choose(circuit, inputs['seed'], inputs['seed_height'], inputs['height']),
        'failed_out': n.and_(n.not_(inputs['seed']), inputs['apply'], inputs['failed']),
    }
    return compile_cell(circuit, inputs, outputs, size=(13, 9), facing={
        'seed': (2, 2, 'N'), 'apply': (6, 1, 'N'), 'seed_height': (1, 0),
        'height': (3, 2, 'E'), 'failed': (7, 0, 'E'),
        'write': (6, 2, 'W'), 'height_out': (3, 0, 'W'), 'failed_out': (6, 1, 'W'),
    })
