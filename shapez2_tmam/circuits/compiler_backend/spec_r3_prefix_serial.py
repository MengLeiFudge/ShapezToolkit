"""装配共享前缀的单列准备、环形快照与高度写回。"""

from ..circuit import Circuit, Literal
from .ported_closure_logic import _eq
from .ported_direct_root import _inputs
from .spec_r3_prefix_apply import apply_tiles, apply_write_cell
from .spec_r3_prefix_ring import RING_BANK, RING_OUTPUTS, ring_tiles
from .spec_r3_prefix_schedule import CURSOR_OUTPUTS, cursor_tiles
from .spec_r3_prefix_tags import mate_height_cell, prepare_tiles
from .stream_pack import Instance, assemble_placed, compile_cell

INPUTS = ('marker', 'mate_marker', 'use_left', *RING_BANK, 'seed', 'seed_height', 'optional_top', 'seed_last')
OUTPUTS = ({name: RING_OUTPUTS[name] for name in ('h0', 'h1', 'h2', 'h3', 'failed')}
           | {name: CURSOR_OUTPUTS[name] for name in ('address', 'quadrant', 'done')})


def _level_relay(source):
    circuit = Circuit()
    inputs = _inputs(circuit, ('level',))
    relay = circuit.add('LogicGateIf', inputs['level'], Literal(1))
    return Instance('level', compile_cell(circuit, inputs, {'out': relay}, size=(5, 5)), {'level': source})


def _cursor_enable():
    circuit = Circuit()
    inputs = _inputs(circuit, ('push', 'seed', 'seed_last'))
    active = circuit.add('LogicGateOr', inputs['seed_last'], circuit.add('LogicGateNot', inputs['seed']))
    enabled = circuit.add('LogicGateIf', inputs['push'], active)
    return Instance('cursor_enable', compile_cell(circuit, inputs, {'value': enabled}, size=(7, 5)),
                    {name: name for name in inputs})


def _optional_top(level):
    circuit = Circuit()
    inputs = _inputs(circuit, ('level', 'optional_top'))
    top = _eq(circuit, inputs['level'], Literal(5))
    optional = circuit.add('LogicGateAnd', top, inputs['optional_top'])
    return Instance('optional_top', compile_cell(circuit, inputs, {'value': optional}, size=(7, 6)),
                    {'level': level, 'optional_top': 'optional_top'})


def build():
    """准备和应用拍共用物理环首。最后一个种子拍拉高 seed_last，下一拍开始准备。"""
    currents = tuple(RING_OUTPUTS[f'h{q}'] for q in range(4))
    tags = {f'tag{q}': RING_OUTPUTS[f'tag{q}'] for q in range(4)}
    level = 'level.out'
    height = currents[0]
    mate = Instance('mate_height', mate_height_cell(), {
        'right': currents[1], 'left': currents[3], 'use_left': 'use_left',
    })
    prep = prepare_tiles({
        'height': height, 'mate_h': 'mate_height.height', 'marker': 'marker',
        'mate_marker': 'mate_marker', 'level': level,
    }, page=2, x=16, y=8)
    write = Instance('prefix_write', apply_write_cell(), {
        'seed': 'seed', 'apply': CURSOR_OUTPUTS['apply'], 'seed_height': 'seed_height',
        'height': 'apply_commit.next_height', 'failed': 'apply_commit.failed',
    })
    ring = ring_tiles(dict(zip(RING_BANK, RING_BANK, strict=True)) | {
        'next_height': 'prefix_write.height_out', 'write_height': 'prefix_write.write',
        'write_tag': CURSOR_OUTPUTS['prepare'], 'next_tag': 'prepare_encode.tag',
        'step_failed': 'prefix_write.failed_out', 'clear_failed': 'seed',
    }, page=0, x=20, y=5)
    apply = apply_tiles(tags | {'height': height, 'level': level, 'optional': 'optional_top.value'}, page=1, x=2, y=3)
    relay = _level_relay(CURSOR_OUTPUTS['level'])
    controls = {name: name for name in RING_BANK} | {'push': 'cursor_enable.value'}
    cursor = cursor_tiles(controls, page=3, x=4, y=1, with_commit=False)
    positions = (*ring, *apply, *prep, (mate, 2, 55, 2), (write, 0, 55, 11), (relay, 0, 7, 14),
                 *cursor, (_cursor_enable(), 3, 66, 28), (_optional_top(level), 1, 64, 22))
    priority = tuple(f'prefix_ring.out_f{i}' for i in (1, 2, 3, 5, 6, 7, 0, 4, 8))
    commands = tuple(CURSOR_OUTPUTS[name] for name in ('level', 'prepare', 'apply'))
    route_first = ('prefix_write.height_out', 'tag_append.value', 'prepare_encode.tag',
                   (tags['tag0'], 1), (tags['tag1'], 1), *priority, 'copy', 'a_load', 'a_keep', 'b_keep',
                   *commands, 'prefix_cursor.out_f0')
    assembly = assemble_placed(
        positions, inputs=INPUTS, outputs=OUTPUTS, foundation='Foundation_2x4', backfill=True,
        grid=((1, 0), (2, 0), (0, 0), (1, -1)), route_budget=3800, route_first=route_first,
        public_sides={'address': 'E', 'quadrant': 'N', 'done': 'N'},
        seam_lanes={
            tags['tag0']: (8, 0), tags['tag1']: (11, 0), tags['tag2']: (28, 1), tags['tag3']: (30, 0),
            (height, 0, 1): (8, 2), (height, 0, 2): (8, 2), currents[1]: (28, 0), currents[3]: (29, 2),
            'prepare_encode.tag': (31, 1), 'apply_commit.next_height': (28, 2), 'apply_commit.failed': (31, 1),
            'a_keep': (8, 2), 'a_load': (9, 2), 'copy': (10, 2), 'b_keep': (11, 2),
            'push': (11, 1), 'seed': (51, 0), CURSOR_OUTPUTS['level']: (-10, 0),
            CURSOR_OUTPUTS['prepare']: (31, 1), CURSOR_OUTPUTS['apply']: (48, 1),
        },
    )
    assembly.report['components'] = {'state': [0], 'apply': [1], 'prepare': [2], 'cursor': [3]}
    return assembly
