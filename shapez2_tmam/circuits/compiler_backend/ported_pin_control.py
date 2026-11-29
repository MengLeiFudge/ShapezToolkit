"""有线 Pin 控制件共用的条件译码与状态保持。"""

from ..circuit import Literal, Ref
from ..corner_program import CornerProgram
from .ported_closure_logic import _choose, _eq
from .ported_pin_enum import _NONE, _ONE, _ZERO, _choice


def _is(c, signal, value):
    return _eq(c, signal, Literal(int(value)))


def _idle(c, signal):
    return CornerProgram(c).or_(_eq(c, signal, _NONE), _eq(c, signal, _ZERO))


def _jump(c, phase, cases, previous=None):
    """各条件互斥。没有转移时总线为空，可接到下一级继续添加规则。"""
    n = CornerProgram(c)
    terms: list[tuple[Ref | Literal, Ref | Literal]] = [
        (Literal(int(dest)), n.and_(_is(c, phase, start), *conditions))
        for start, dest, *conditions in cases
    ]
    if previous is not None:
        terms.append((previous, _ONE))
    return _choice(c, terms)


def _hold(c, phase, jump):
    return _choose(c, _eq(c, jump, _NONE), phase, jump)
