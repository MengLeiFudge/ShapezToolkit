"""冻结计划与 AC/BC 发令器共用四条主时钟相线。"""

from .spec_r3_acbc_output import OUTPUTS as ACBC_OUTPUTS, SLOTS, output_tiles
from .spec_r3_clock import strobe_tiles
from .spec_r3_plan_store import OUTPUTS as PLAN_OUTPUTS, _RESULTS, plan_tiles
from .stream_pack import assemble_placed

PHASES = ('p0', 'p1', 'p2', 'armed')
PACKET = ('ticket', 'operation', 'operand', 'done')
INPUTS = (*PHASES, 'run', 'capture', 'ack', *SLOTS, 'pins')


def gateway_tiles(links, *, plan_page, output_page, clock_page):
    """发令器取数与同号应答沿用冻结计划协议，写入和保持共用同一相位译码。"""
    strobes, clocks = strobe_tiles({name: links[name] for name in PHASES}, page=clock_page, x=32, y=10)
    plan = clocks | {name: links[name] for name in ('run', 'capture', *SLOTS, 'pins')}
    plan['address'] = ACBC_OUTPUTS['read_slot']
    emitter = clocks | {'run': PLAN_OUTPUTS['ready'], 'pins': PLAN_OUTPUTS['pins'], 'value': PLAN_OUTPUTS['value'],
                        'ack': links['ack']}
    store, _ = plan_tiles(plan, page=plan_page, x=1, y=1)
    output, _ = output_tiles(emitter, page=output_page, x=0, y=0)
    return (*store, *output, *strobes), {name: ACBC_OUTPUTS[name] for name in PACKET}


def build():
    """公开主时钟输入以及同号应答、计划写口和 AC/BC 包。"""
    parts, outputs = gateway_tiles(dict(zip(INPUTS, INPUTS, strict=True)), plan_page=0, output_page=1, clock_page=2)
    assembly = assemble_placed(
        parts, inputs=INPUTS, outputs=outputs, foundation='Foundation_2x4', backfill=True,
        islands=(('Foundation_2x4', 0, 2), ('Foundation_2x4', 0, 0), ('Foundation_2x4', 4, 1)),
        public_sides=dict.fromkeys(PHASES, 'E'), route_budget=3500,
        route_first=('phase_b.copy', 'phase_a.a_keep', *PHASES, ('phase_b.push', 1), *_RESULTS,
                     'plan_commit.push', 'plan_commit.copy', 'plan_bank.out_f19', 'plan_bank.out_f20',
                     'acbc_cursor.out_f0', 'acbc_next.value',
                     'acbc_permit.active', PLAN_OUTPUTS['ready'], ACBC_OUTPUTS['read_slot'], *SLOTS),
    )
    assembly.report['components'] = {'plan': [0], 'acbc': [1], 'strobes': [2]}
    return assembly
