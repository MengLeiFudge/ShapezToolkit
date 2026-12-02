"""从根与尾两路原色行生成选定向外发布的叶端接缝。"""

from functools import partial

from . import ported_leaf_packets as packet
from ._leaf_floor import LeafFloor
from ._leaf_layout import _graph, _wire
from ._parallel import compute_scope, ordered_map
from .ported_closure_logic import _choose, _gate
from .ported_factory_rows import _add, _fanout, _parts as _material_parts
from .ported_floor_overlay import trim_unused_wires
from .ported_floor_wires import orient
from .ported_layout import Notch
from .ported_leaf_recipe import _build_part
from .ported_pin_enum import _place
from .ported_pin_filter import _omit_ports, _side_lines

_HEIGHTS = tuple(f'h{q}' for q in range(4))
_ROWS = tuple(f'row{z}' for z in range(5))
_WORDS = tuple(f'word{q}' for q in range(4))
_SELECT = ('tail_select', 'root_alternate', 'tail_alternate')
_CAPTURE = ('tail_select', 'capture_root')
_CONTROL = ('capture', 'chosen', 'optional_top')
_INPUTS = (*_CAPTURE, *_SELECT[1:],
           *(f'root_{name}' for name in _HEIGHTS), *(f'tail_{name}' for name in _HEIGHTS),
           'root_target', *(f'tail_{name}' for name in _ROWS))
_OUTPUTS = (*_CONTROL, 'alternate', *_HEIGHTS, *_ROWS, *_WORDS)


def _capture(c, p):
    capture = _gate(c, 'Or', p['tail_select'], p['capture_root'])
    return {'capture': capture, 'chosen': _gate(c, 'Or', capture, capture),
            'optional_top': p['tail_select']}


def _fields(c, p):
    alternate = _choose(c, p['tail_select'], p['tail_alternate'], p['root_alternate'])
    heights = {name: _choose(c, p['tail_select'], p[f'tail_{name}'], p[f'root_{name}']) for name in _HEIGHTS}
    return _capture(c, p) | {'alternate': alternate} | heights


def _row(z, root, c, p):
    name = f'row{z}'
    alternate = _choose(c, p['tail_select'], p['tail_alternate'], p['root_alternate'])
    method = 'original_row_4' if z == 4 else f'read_bound_row{z}'
    original = packet.call(c, 'shape_methods', method, p, target=p[root])
    base = _choose(c, p['tail_select'], p[f'tail_{name}'], original)
    row = _choose(c, alternate, c.add('VirtualRotatorCCW', base), base)
    outputs = {name: row} | {f'{name}_{key}': value for key, value in _fanout(c, {'row': row}).items()}
    if z:
        outputs[f'root_remaining{z - 1}'] = packet.call(c, 'shape_methods', f'remaining_after_row{z}', p, target=p[root])
    return outputs


def _tasks():
    for z in reversed(range(len(_ROWS))):
        root = 'root_target' if z == 4 else f'root_remaining{z}'
        yield f'pick_row{z}', packet.part((*_SELECT, root, f'tail_row{z}'), partial(_row, z, root))


def _parts():
    tasks = tuple(_tasks())
    groups = ordered_map(_build_part, tasks)
    parts = {name: part for name, part in _material_parts(with_bounds=False).items() if name.startswith('column')}
    for name, (bp, report) in parts.items():
        if name.startswith('column'):
            extra = tuple(field for field in report['outputs'] if field not in _WORDS)
            _omit_ports(bp, report['outputs'], extra)
    for (name, model), group in zip(tasks, groups, strict=True):
        mapping = {field: field for field in (*model.inputs, *model.outputs)}
        _add(parts, {key: orient(value[0]) for key, value in group.items()}, name, mapping)
    heights = (*(f'root_{name}' for name in _HEIGHTS), *(f'tail_{name}' for name in _HEIGHTS))
    fields = packet.part((*_SELECT, 'capture_root', *heights), _fields)
    root_heights = tuple(f'root_{name}' for name in _HEIGHTS)
    others = tuple(name for name in fields.inputs if name not in root_heights)
    inputs = {name: Notch(2, 8 + i % 4, i // 4, 'W') for i, name in enumerate(others)}
    inputs.update({name: Notch(17, 8 + i, 2, 'E') for i, name in enumerate(root_heights)})
    outputs = {name: Notch(17, 8 + i % 4, i // 4, 'E') for i, name in enumerate(fields.outputs)}
    parts['fields'] = orient(_place(fields, inputs=inputs, outputs=outputs, separate=False))
    return parts


@compute_scope()
def build():
    """发布选中的捕获、顶层开关、四列高度以及旋转后的行与标记字。"""
    parts = _parts()
    origins, nets = _graph(parts, _INPUTS)
    published = {origins[field]: field for field in _OUTPUTS if origins[field] in nets}
    placement = {f'pick_row{z}': (0, 2 * (4 - z)) for z in range(5)}
    placement.update({f'column{q}': (5 + 7 * (q % 2), 5 * (q // 2)) for q in range(4)})
    placement['fields'] = (17, 10)
    placed = {name: (*part, placement[name]) for name, part in parts.items()}
    bounds = -5, -4, 20, 15
    placed['mode'] = (*orient(_side_lines(('tail_select',)), 1), (-2, -2))
    nets['mode', 'tail_select'] = nets.pop((None, 'tail_select'))
    placed['turn'] = (*orient(_side_lines(('tail_alternate',))), (-3, 4))
    nets['turn', 'tail_alternate'] = nets.pop((None, 'tail_alternate'))
    faces = {name: 0 for name in _OUTPUTS} | {name: 3 for name in _INPUTS}
    faces.update({name: 2 for name in _INPUTS if name.startswith('tail_')})
    faces.update({f'root_{name}': 0 for name in _HEIGHTS})
    bp, report = trim_unused_wires(*_wire(placed, nets, published, bounds,
                                          partial(LeafFloor, faces=faces, use_jumps=False),
                                          blank_cost=0, route_attempts=48, retries=2,
                                          priority=(('mode', 'tail_select'), ('turn', 'tail_alternate'))))
    if set(report['inputs']) != set(_INPUTS) or set(report['outputs']) != set(_OUTPUTS):
        raise ValueError('叶端接缝端口与接口表不一致')
    report.update(component='factory-leaf-wired')
    return bp, report
