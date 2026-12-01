"""整厂 Pin 证书、正向检查与共享支撑请求的组合接线。"""

import argparse
from pathlib import Path

from ..circuit import Literal
from ..corner_program import CornerProgram
from . import _write_blueprint, ported_pin_filter, ported_support_hub
from . import ported_leaf_packets as packet
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _wire
from ._parallel import compute_scope, ordered_map
from .ported_closure_logic import _eq
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import orient
from .ported_leaf_recipe import _build_part
from .ported_pin_enum import _ONE, _ZERO, _choice
from .ported_replay import BatchReplay


def _request(c, p):
    n = CornerProgram(c)
    active = n.and_(p['enable'], p['armed'], p['tuple_ready'])
    isolated = n.not_(n.or_(p['preflight_req'], p['s_req']))
    # REPLAY 发独立图像请求，已锁存结果的 ACCEPTED 不占扫描器。
    granted = n.and_(active, isolated, n.not_(p['accepted']))
    replaying = p['replay']
    replay_owns = n.and_(granted, replaying)
    pending = n.or_(_eq(c, p['plan_request'], _ONE), _eq(c, p['plan_request'], Literal(2)))
    plan_owns = n.and_(granted, n.not_(replaying), pending)
    request = _choice(c, ((p['plan_request'], plan_owns), (_ONE, replay_owns),
                          (_ZERO, n.not_(n.or_(plan_owns, replay_owns)))))
    return {'scan_request': request, 'plan_owns': plan_owns, 'replay_owns': replay_owns, 'active': active}


def _returns(c, p):
    n = CornerProgram(c)
    planner = n.and_(p['plan_owns'], p['scan_ready'])
    replay = n.and_(p['replay_owns'], p['scan_ready'])
    return {'filter_ready': planner, 'filter_ok': n.and_(planner, p['scan_ok']),
            'replay_done': replay, 'replay_ok': n.and_(replay, p['cap_valid'], p['scan_ok'])}


def _certificate(c, p):
    n = CornerProgram(c)
    closure = n.and_(p['active'], p['closure_start'])
    chosen = n.and_(closure, p['cap_valid'], p['chosen'], n.not_(p['exhausted']))
    exhausted = n.and_(closure, n.or_(n.not_(p['cap_valid']), p['exhausted']))
    ready = n.and_(p['active'], p['proof'])
    # 成员只有在顶盖枚举器确认递归准入后才会提出 skip_start。
    allowed = n.or_(chosen, p['skip_start'])
    return {'closure_chosen': chosen, 'closure_exhausted': exhausted,
            'proof_done': ready, 'proof_ok': n.and_(ready, p['cap_valid'], allowed)}


def models():
    """通过实装电路的完成与结果信号驱动调度器。"""
    yield 'request', packet.part(('enable', 'armed', 'tuple_ready', 'preflight_req', 's_req',
                                  'replay', 'accepted', 'plan_request'), _request)
    yield 'returns', packet.part(('plan_owns', 'replay_owns', 'scan_ready', 'scan_ok', 'cap_valid'), _returns)
    yield 'certificate', packet.part(('active', 'closure_start', 'cap_valid', 'chosen', 'exhausted',
                                      'proof', 'skip_start'), _certificate)


def wire(scan):
    """接一份真实支撑枢纽，共用预检和 S 端口用作 Pin 请求的优先门控。"""
    bp, interface = orient(scan)
    interface['inputs']['scan_request'] = interface['inputs'].pop('filter_request')
    for field in ('ready', 'ok'):
        interface['outputs'][f'scan_{field}'] = interface['outputs'].pop(f'filter_{field}')
    parts = {'scan': (bp, interface)}
    for groups in ordered_map(_build_part, models()):
        parts.update({name: orient(part) for name, (part, _) in groups.items()})
    locations = {'scan': (0, 0), 'request': (15, 18), 'returns': (16, -3), 'certificate': (11, 18)}
    placed = {name: (*part, locations[name]) for name, part in parts.items()}
    fields = {name for _, report in parts.values() for name in report['inputs']}
    _, nets = _graph(parts, fields)
    plan = {source: targets for source, targets in nets.items() if source[0] is not None or len(targets) > 1}
    bp, report = trim_unused_wires(*_wire(placed, plan, {}, (-4, -5, 44, 22), LeafFloor, blank_cost=2,
                                          route_attempts=48, retries=5,
                                          priority=(('request', 'scan_request'), ('scan', 'scan_ready'), ('scan', 'scan_ok'))))
    replay = BatchReplay(bp, report)
    if replay.feedback_components:
        raise ValueError('Pin 证书与图像回报板存在反馈环')
    report.update(component='pin-proof-scan-linked', dependency_nodes=replay.combinational_depth())
    return bp, report


@compute_scope()
def build():
    return wire(ported_pin_filter.link(ported_support_hub.build(), ported_pin_filter.build()))


def main():
    parser = argparse.ArgumentParser(description='生成 Pin 证书回报和共享扫描联测蓝图')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    try:
        _write_blueprint(*build(), args.output)
    except (OSError, ValueError) as error:
        parser.error(str(error))


if __name__ == '__main__':
    main()
