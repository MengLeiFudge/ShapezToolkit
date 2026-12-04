"""装配共享前缀的单列准备、环形快照与高度写回。"""

from ..circuit import Circuit, Literal
from .ported_closure_logic import _eq
from .ported_direct_root import _inputs
from .spec_r3_prefix_apply import apply_tiles, apply_write_cell
from .spec_r3_prefix_material import MARKER_OUTPUTS, material_tiles
from .spec_r3_prefix_ring import RING_BANK, RING_OUTPUTS, ring_tiles
from .spec_r3_prefix_schedule import CURSOR_OUTPUTS, cursor_tiles
from .spec_r3_prefix_tags import mate_height_cell, prepare_tiles
from .spec_r3_scan_path import _seam_bus
from .spec_r3_seed_sequence import OUTPUTS as SEQUENCE_OUTPUTS, sequence_tiles
from .stream_pack import Instance, assemble_placed, compile_cell, turn_cell

INPUTS = ('marker', 'mate_marker', 'use_left', *RING_BANK, 'seed', 'seed_height', 'optional_top', 'seed_last')
OUTPUTS = ({name: RING_OUTPUTS[name] for name in ('h0', 'h1', 'h2', 'h3', 'failed')}
           | {name: CURSOR_OUTPUTS[name] for name in ('address', 'quadrant', 'done')})


def _value_relay(name, source):
    circuit = Circuit()
    inputs = _inputs(circuit, ('value',))
    relay = circuit.add('LogicGateIf', inputs['value'], Literal(1))
    return Instance(name, compile_cell(circuit, inputs, {'out': relay}, size=(5, 5)), {'value': source})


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


_MATERIAL_SITES = {
    'material_peel': (4, 4), 'material_turns': (2, 15),
    'turn_lower': (22, 24), 'orient_lower': (33, 25), 'mate_lower': (44, 27),
    'material_key_mate': (58, 25), 'material_mate': (68, 14), 'material_current': (20, 10),
    'prepare_own': (26, 10), 'prepare_mate': (39, 10), 'prepare_anchor': (51, 9),
    'prepare_missing': (2, 8), 'prepare_pending': (26, 18), 'prepare_encode': (43, 17),
}


def _seed_sequence(positions: tuple[tuple[Instance, int, int, int], ...]):
    ring_inputs = {'seed': SEQUENCE_OUTPUTS['seed'], 'seed_height': SEQUENCE_OUTPUTS['seed_height'],
                   'seed_last': SEQUENCE_OUTPUTS['seed_last'], 'push': SEQUENCE_OUTPUTS['prefix_push'],
                   'copy': SEQUENCE_OUTPUTS['prefix_copy']}
    clock = ('a_keep', 'a_load', 'b_keep')
    raw_lanes = {name: (1, z) for z, name in enumerate(clock)} | {'cut': (2, 0)}
    raw = Instance('seed_clock_bridge', _seam_bus(raw_lanes), {name: name for name in raw_lanes})
    names = ('seed', 'seed_last', 'push', 'copy', *raw_lanes, 'done')
    lanes = {name: (2 * i + 1, i % 3) for i, name in enumerate(names)}
    bridge = Instance('prefix_seed_bridge', _seam_bus(lanes, southbound=('done',), height=5),
                      {name: ring_inputs[name] for name in names[:4]}
                      | {name: f'seed_clock_bridge.{name}_out' for name in raw_lanes}
                      | {'done': CURSOR_OUTPUTS['done']})
    cursor_inputs = {name: f'prefix_seed_bridge.{name}_out' for name in names[:-1]}
    ring_inputs |= {name: cursor_inputs[name] for name in clock}
    result = []
    for tile, page, x, y in positions:
        links = (ring_inputs if page == 0 else cursor_inputs if page == 3
                 else {'cut': cursor_inputs['cut']} if page == 2 else {})
        result.append((Instance(tile.name, tile.cell, {key: links.get(net, net) for key, net in tile.inputs.items()}),
                       page, x, y))
    ext = ('run', 'pair_done', 'left', 'right')
    links = {name: name for name in (*RING_BANK, 'cut', *ext)} | {'prefix_done': 'prefix_seed_bridge.done_out'}
    controller, _ = sequence_tiles(links, page=4, x=0, y=0)
    return (*result, (bridge, 0, 8, 22), (raw, 4, 18, 24), *controller), ext, ring_inputs


def build(*, packed_order=False, internal_seed=False):
    """准备和应用拍共用物理环首。最后一个种子拍拉高 seed_last。

    packed_order 读取一份五层材料形和固定切向。调用方在 done 后停步，
    保持四列高度处于原始顺序，再供原色投影读取。
    internal_seed 接收两次列对递推的回报，并在前缀完成后保持高度。
    hybrid_start 表示高度已就绪，调用方仍须检查前缀的可行性。
    """
    packed_order |= internal_seed
    currents = tuple(RING_OUTPUTS[f'h{q}'] for q in range(4))
    tags = {f'tag{q}': RING_OUTPUTS[f'tag{q}'] for q in range(4)}
    level = 'level.out'
    height = currents[0]
    markers = MARKER_OUTPUTS if packed_order else {name: name for name in MARKER_OUTPUTS}
    mate = Instance('mate_height', mate_height_cell(), {
        'right': currents[1], 'left': currents[3], 'use_left': markers['use_left'],
    })
    prep = prepare_tiles({
        'height': height, 'mate_h': 'mate_height.height', 'level': level,
        **{name: markers[name] for name in ('marker', 'mate_marker')},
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
    relay = _value_relay('level', CURSOR_OUTPUTS['level'])
    controls = {name: name for name in RING_BANK} | {'push': 'cursor_enable.value'}
    cursor = cursor_tiles(controls, page=3, x=4, y=1, with_commit=False)
    positions = (*ring, *apply, *prep, (mate, 2, 55, 2), (write, 0, 55, 11), (relay, 0, 7, 14),
                 *cursor, (_cursor_enable(), 3, 66, 28), (_optional_top(level), 1, 64, 22))
    priority = tuple(f'prefix_ring.out_f{i}' for i in (1, 2, 3, 5, 6, 7, 0, 4, 8))
    commands = tuple(CURSOR_OUTPUTS[name] for name in ('level', 'prepare', 'apply'))
    route_first = ('prefix_write.height_out', 'tag_append.value', 'prepare_encode.tag',
                   (tags['tag0'], 1), (tags['tag1'], 1), *priority, 'copy', 'a_load', 'a_keep', 'b_keep',
                   *commands, 'prefix_cursor.out_f0')
    inputs = INPUTS
    material_lanes = {}
    if packed_order:
        material_lanes = {CURSOR_OUTPUTS['quadrant']: (9, 0), 'quadrant_relay.out': (28, 1)}
        readers = material_tiles({'word': 'word', 'level': level, 'quadrant': 'quadrant_relay.out', 'cut': 'cut'},
                                 page=2, x=2, y=1)
        readers = tuple((Instance(tile.name, turn_cell(tile.cell), tile.inputs), page, x, y)
                        if tile.name == 'material_mate' else (tile, page, x, y) for tile, page, x, y in readers)
        quadrant = _value_relay('quadrant_relay', CURSOR_OUTPUTS['quadrant'])
        positions = tuple((tile, page, *_MATERIAL_SITES.get(tile.name, (x, y)))
                          for tile, page, x, y in (*positions, *readers) if tile.name != 'mate_height')
        positions = (*positions, (quadrant, 0, 9, 5), (mate, 2, 3, 24))
        inputs = (*[name for name in inputs if name not in markers], 'word', 'cut')
        route_first = ('prepare_own.kept', 'prepare_missing.missing', 'prepare_mate.crystal',
                       'material_turns.odd', 'material_turns.opposite',
                       *MARKER_OUTPUTS.values(),
                       *((f'material_peel.layer{z}', 2) for z in range(5)), *route_first)
    grid = ((1, 0), (2, 0), (0, 0), (1, -1))
    outputs = OUTPUTS
    if internal_seed:
        positions, inputs_extra, ring_inputs = _seed_sequence(positions)
        grid = (*grid, (1, 1))
        inputs = (*[name for name in inputs if name not in {'seed', 'seed_height', 'seed_last', 'copy'}], *inputs_extra)
        outputs = {name: SEQUENCE_OUTPUTS[name] for name in ('pair', 'pair_push', 'hybrid_start')}
        route_first = (('seed_clock_bridge.cut_out', 4), ('prefix_seed_bridge.done_out', 4),
                       ('seed_clock_bridge.a_load_out', 4), ('seed_clock_bridge.b_keep_out', 4),
                       (currents[2], 0), (tags['tag1'], 0), 'prefix_write.write', 'height_append.value',
                       CURSOR_OUTPUTS['done'], *ring_inputs.values(),
                       *(f'prefix_seed_bridge.{name}_out' for name in ('seed', 'seed_last', 'push', 'copy')), *route_first)
    assembly = assemble_placed(
        positions, inputs=inputs, outputs=outputs, foundation='Foundation_2x4', backfill=True,
        grid=grid, route_budget=3800, route_first=route_first,
        public_sides={'address': 'E', 'quadrant': 'N', 'done': 'N'},
        seam_lanes={
            tags['tag0']: (8, 0), tags['tag1']: (11, 0), tags['tag2']: (28, 1), tags['tag3']: (30, 0),
            (height, 0, 1): (8, 2), (height, 0, 2): (8, 2), currents[1]: (28, 0), currents[3]: (29, 2),
            'prepare_encode.tag': (31, 1), 'apply_commit.next_height': (28, 2), 'apply_commit.failed': (31, 1),
            'a_keep': (8, 2), 'a_load': (9, 2), 'copy': (10, 2), 'b_keep': (11, 2),
            'push': (11, 1), 'seed': (51, 0), CURSOR_OUTPUTS['level']: (-10, 0),
            CURSOR_OUTPUTS['prepare']: (31, 1), CURSOR_OUTPUTS['apply']: (48, 1),
            **material_lanes,
        },
    )
    assembly.report['components'] = {'state': [0], 'apply': [1], 'prepare': [2], 'cursor': [3]}
    if internal_seed:
        assembly.report['components']['seed_sequence'] = [4]
    return assembly
