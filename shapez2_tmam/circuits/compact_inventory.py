"""按现行整厂的复制循环盘点可复用网表。只建逻辑模型。"""

import json
from collections import Counter

from .circuit import Literal
from .compiler_backend import (
    ported_closure_logic as closure,
    ported_factory_rows as rows,
    ported_kg_support as kg,
    ported_leaf_snapshot as snapshot,
    ported_pin_enum as pin,
    ported_prefix_scan as prefix,
    ported_recipe_step as step,
    ported_tail_frame_store as frames,
    ported_two_pass as verify,
)
from .compiler_backend.ported_pin_enum import _NONE, _ZERO

# ca97016 的正式蓝图逐建筑分类。源模型计数用于估算复用份额，旧成图无方法身份。
FACTORY_DEVICES = {'logic': 23171, 'virtual': 2901, 'constants': 10332}


def _templates():
    """每项对应一个真实复制位置。按参数分开统计后再汇总。"""
    steps = Counter(direction for _, direction, _, _ in kg._STEPS)
    for down, direction in ((False, 'up'), (True, 'down')):
        for back, half in ((False, 'front'), (True, 'back')):
            yield f'kg.seed.{direction}.{half}', kg._row_seed(down, back), steps[direction]
    repeats = steps['up'] + steps['down']
    yield 'kg.spread', kg._row_spread(), repeats
    yield 'kg.pack', kg._pack(), repeats
    for back, half in ((False, 'front'), (True, 'back')):
        yield f'kg.validate.{half}', kg._validate_row(False, back), 3
    for name, model in rows._model_tasks(with_bounds=True):
        if name == 'rows':
            # 尾控节点材料行、Pin 枚举材料行、固定五行递归闭包各五处。
            yield 'rows.rotate', model, 15
        elif name == 'bound':
            yield 'rows.bound', model, 8
    for level in range(1, 6):
        yield f'column.target.read.{level}', closure._target_column_reader(level), 4
        yield f'column.rows.read.{level}', closure._target_column_reader(level, from_rows=True), 12
        yield f'column.check.{level - 1}', closure._material_column_layer(level - 1), 16
    # 根入口和 Pin 固定五行闭包各包含两条五轮扫描及四个半形见证。
    for cut in range(2):
        yield f'prefix.front.cut{cut}', prefix._front(5, alternate=bool(cut)), 10
    yield 'prefix.back', prefix._back(5), 20
    yield 'seed.order', closure._order_pair(), 8
    row_count = len(frames.TARGET_ROWS) + len(frames.PUSHED_ROWS)
    cursor_count = sum(map(len, frames.CURSORS.values()))
    for depth in frames._DEPTHS:
        yield f'frame.row.{depth}', frames._field(depth, False), row_count
        yield f'frame.cursor.{depth}', frames._field(depth, True), cursor_count
    groups = len(snapshot.FIELDS) // 3
    yield 'snapshot.data', snapshot._bank_model(3, True), groups
    yield 'pin.column_register', pin._column_register(), 4
    yield 'verify.state.zero', verify._memory(_ZERO), 1
    yield 'verify.state.empty', verify._memory(_NONE), 2
    yield 'verify.slot.0', verify._memory(slot=0), 1
    yield 'verify.slot.1', verify._memory(slot=1), 1
    yield 'verify.slot.2-5', verify._memory(slot=2), 4
    yield 'verify.packet_field', verify._packet_field(), len(verify._FIELDS)
    for slot in range(len(verify._SLOT_NAMES)):
        yield f'step.read.{slot}', step._slot_read(slot), 1
    yield 'step.write', step._slot_write(last=False), len(verify._SLOT_NAMES) - 1
    yield 'step.write.last', step._slot_write(last=True), 1


def inventory():
    """返回模板逻辑数、调用份数和相对成图器件数的比例。"""
    total = sum(FACTORY_DEVICES.values())
    templates = []
    for name, model, copies in _templates():
        gates = tuple(model.gates.values())
        constants = sum(gate.kind == 'ConstantSignal' for gate in gates)
        devices = len(gates)
        templates.append({'template': name, 'logic_and_virtual': devices - constants,
                          'explicit_constants': constants,
                          'literal_uses': sum(isinstance(arg, Literal) for gate in gates for arg in gate.inputs),
                          'copies': copies, 'model_devices': devices * copies,
                          'share_of_native_devices': devices * copies / total})
    return {'native_devices': FACTORY_DEVICES, 'templates': templates,
            'traced_model_devices': sum(row['model_devices'] for row in templates)}


if __name__ == '__main__':
    print(json.dumps(inventory(), ensure_ascii=False, indent=2))
