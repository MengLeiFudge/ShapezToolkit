"""按方向、释放阶段与步号共用一条有线查询链。"""

from ...synthesis.corner_release_steps import corner_release_word
from ...synthesis.physics import Rules
from ...synthesis.release_packet import release_handoff_word
from ..circuit import Literal
from .ported_closure_logic import _choose, _eq, _gate, _lt
from .ported_join import join_components
from .ported_pin_catalog import _ROWS, _tile

_RULES = Rules()
_STAGES = range(9)
_STEPS = range(20)


def _digit(value):
    # 实心行保证 VirtualStacker 保留键的层序。每一格是一位四进制。
    parts = 'CRSW'
    return _RULES.parse(''.join(parts[(value >> shift) & 3] + 'u' for shift in (0, 2, 4, 6)))


def _key(stage, step, ccw):
    return _RULES.stack(_digit(step), _stage_code(stage, ccw))


def _stage_code(stage, ccw):
    row = _digit(stage + 1)
    return _RULES.rotate(row, 2) if ccw else row


def records():
    for stage in _STAGES:
        if stage == 3:
            continue  # 顶针段的结束位置由输入 pins 决定。
        for step in _STEPS:
            for ccw in (False, True):
                word = corner_release_word(stage, step, ccw, 3, release_handoff_word(step, ccw), 0)
                if word:
                    yield _key(stage, step, ccw), word


def stage_code(stage):
    return _stage_code(stage, False)


def address(c, p):
    code = p['release_stage_code']
    rotate = c.add('VirtualRotator', c.add('VirtualRotator', code))
    upper = _choose(c, p['ccw'], rotate, code)
    return {'release_key': c.add('VirtualStacker', p['release_step_code'], upper)}


def step_code(step):
    return _digit(step)


def output(c, p):
    active = _eq(c, p['stage'], Literal(3))
    pins = _gate(c, 'If', Literal(6), _lt(c, p['step'], p['pins']))
    return {'release_word': _choose(c, active, pins, p['release_lookup'])}


def build():
    entries = tuple(records())
    if len(dict(entries)) != len(entries):
        raise ValueError('释放查询地址重复')
    capacity = len(_ROWS) * 3
    width = (len(entries) + capacity - 1) // capacity
    parts, links = {}, []
    for index in range(width):
        first, last = index == 0, index == width - 1
        group = entries[index * len(entries) // width:(index + 1) * len(entries) // width]
        parts[f'rom{index}'] = (*_tile(group, first=first, last=last), (index, 0))
        if not first:
            links.extend((f'rom{index-1}', key, f'rom{index}', key) for key in ('word', 'page'))
    bp, report = join_components(parts, links)
    report['inputs'] = {'release_key': report['inputs']['rom0_word']}
    report['outputs'] = {'release_lookup': report['outputs'][f'rom{width-1}_page']}
    return (bp, report), (width, 1)
