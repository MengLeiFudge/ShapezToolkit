"""按生产复制循环和最终原生布局盘点可复用网表。"""

import argparse
import json
from collections import Counter
from hashlib import sha256
from pathlib import Path
from time import perf_counter

from ..blueprint_web.codec import decode
from ..mari.blueprint import _kind
from .circuit import Literal
from .compact_audit import _RADIO, _SHORT, _board, _short_links
from .factory_assembly.recipe import MAX_STAGES
from .compiler_backend import (
    ported_closure_logic as closure,
    ported_factory_rows as rows,
    ported_kg_support as kg,
    ported_leaf_recipe as leaf_recipe,
    ported_leaf_release as release,
    ported_leaf_snapshot as snapshot,
    ported_pin_catalog as catalog,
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
    for name, model in leaf_recipe._specifications():
        yield f'leaf_recipe.{name}', model, 1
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
    for name, copies in (('pin.catalog_row', sum(1 for _ in catalog._records())),
                         ('leaf_recipe.release_row', sum(1 for _ in release.records())),
                         ('verify.successor_row', MAX_STAGES)):
        # 原生查表每项是两个直接贴接的门和两个原色或整数常量。
        templates.append({'template': name, 'logic_and_virtual': 2, 'explicit_constants': 2, 'literal_uses': 0,
                          'copies': copies, 'model_devices': 4 * copies, 'share_of_native_devices': 4 * copies / total})
    return {'native_devices': FACTORY_DEVICES, 'templates': templates,
            'traced_model_devices': sum(row['model_devices'] for row in templates)}



DEFAULT_BLUEPRINT = 'shapez2_tmam/blueprints/电路/四象限五层/factory-v1.spz2bp'
_COMPUTE = ('logic', 'virtual', 'constants')
_GROUPS = ('tail_s_pin', 'success_leaf_verifier', 'remainder', 'unowned_corridor')
_REGION = {'tail': 'tail_s_pin', 'success': 'success_leaf_verifier', 'leaf': 'success_leaf_verifier',
           'verdict': 'success_leaf_verifier', 'verify': 'success_leaf_verifier'}
_GENERATORS = {'root': 'ported_root_gateway.build(factory_ports=True)', 'entry': 'ported_target_closure.unify()',
               'tail': 'ported_factory_tail_search.build()', 'leaf': 'ported_factory_leaf.build()',
               'success': 'ported_success_path.build(factory_edge=True)'}
_PLATFORM_TARGET = 90


def _group(name):
    return _REGION.get(name.split('_')[0], 'remainder') if name else 'unowned_corridor'


def _entries(value):
    return value['$values'] if isinstance(value, dict) else value or []


def _category(kind):
    if kind == 'ConstantSignal':
        return 'constants'
    if kind.startswith('LogicGate'):
        return 'logic'
    if kind.startswith('Virtual'):
        return 'virtual'
    if kind in _RADIO:
        return 'radios'
    return 'wiring' if kind.startswith('Wire') else 'other'


def _template(platform, entries):
    # 保留平台相对坐标、朝向、原生变体、配置与导线。世界平移及序列化字段顺序不改变模板。
    records = sorted(((e.get('X', 0), e.get('Y', 0), e.get('L', 0), e['T'], e.get('R', 0),
                       {key: value for key, value in e.items() if key not in {'X', 'Y', 'L', 'T', 'R'}})
                      for e in entries), key=lambda e: e[:5])
    data = json.dumps((platform['T'], platform.get('R', 0), records), sort_keys=True, separators=(',', ':'))
    return sha256(data.encode()).hexdigest()


def _compute(tally):
    return sum(tally.get(kind, 0) for kind in _COMPUTE)


def _count_boards(rows):
    counts = Counter()
    for row in rows:
        counts.update(row['devices'])
    return {'old_boards': len(rows), 'devices': dict(sorted(counts.items())), 'compute': _compute(counts)}


def _partition(rows, links):
    """按区域把带计算器件的旧实例编入目标大板清单，并度量现有接线的切边。"""
    ranked = {name: [r for r in rows if r['region'] == name and r['compute']] for name in _GROUPS}
    counts = {name: sum(r['compute'] for r in boards) for name, boards in ranked.items() if boards}
    total = sum(counts.values())
    if not total:
        return []
    exact = {name: count * _PLATFORM_TARGET / total for name, count in counts.items()}
    budget = {name: int(value) for name, value in exact.items()}
    ranked_regions = sorted(exact, key=lambda name: (budget[name] - exact[name], name))
    for name in ranked_regions[:_PLATFORM_TARGET - sum(budget.values())]:
        budget[name] += 1
    partitions = []
    membership = {}
    for name, count in budget.items():
        parts = [[] for _ in range(count)]
        used = 0
        for row in ranked[name]:
            # 按累计门量中点分配整份旧板实例，使源构建的相邻实例尽量同板。
            index = min(count - 1, (2 * used + row['compute']) * count // (2 * counts[name]))
            parts[index].append(row)
            used += row['compute']
        for i, boards in enumerate(parts, 1):
            key = f'{name}/{i}'
            membership.update({row['board']: key for row in boards})
            partitions.append({'name': key, 'region': name, 'target_foundation': '3x3',
                               'old_instances': [r['board'] for r in boards],
                               'template_instances': dict(Counter(r['template'] for r in boards)),
                               'modules': sorted({r['module'] for r in boards}),
                               **_count_boards(boards), 'pairs_to_other_partitions': 0,
                               'pairs_via_unassigned_relay': 0})
    indexed = {part['name']: part for part in partitions}
    for link in links:
        start, end = membership.get(link['from']), membership.get(link['to'])
        if start == end:
            continue
        category = 'pairs_to_other_partitions' if start and end else 'pairs_via_unassigned_relay'
        for key in (start, end):
            if key is not None:
                indexed[key][category] += 1
    return partitions


def native_inventory(blueprint=DEFAULT_BLUEPRINT):
    """按接口表归属和可复算原生模板覆盖全部计算器件。"""
    start = perf_counter()
    path = Path(blueprint)
    sheet = json.loads(path.with_suffix('.json').read_text(encoding='utf-8'))
    raw = _entries(decode(path.read_text(encoding='utf-8-sig')).body.get('Entries'))
    owner = {}
    for module, indexes in sheet['components'].items():
        for i in indexes:
            if i in owner or not 0 <= i < len(raw):
                raise ValueError(f'平台 {i} 的模块归属重叠或越界')
            owner[i] = module
    rows, geometry = [], []
    templates = {}
    for i, platform in enumerate(raw):
        entries = _entries(platform.get('B', {}).get('Entries'))
        kinds = Counter(_kind(entry) for entry in entries)
        devices = Counter()
        for kind, count in kinds.items():
            devices[_category(kind)] += count
        compute = _compute(devices)
        module = owner.get(i)
        region = _group(module)
        options = _board(i, platform, entries)
        geometry.append(options)
        digest = None
        if compute:
            if module is None:
                raise ValueError(f'带计算器件的平台 {i} 缺少接口表模块归属')
            digest = _template(platform, entries)
            template = templates.setdefault(digest, {'instances': [], 'devices': dict(devices),
                                                     'kinds': dict(kinds), 'foundation': platform['T']})
            template['instances'].append(i)
        rows.append({'board': i, 'module': module, 'region': region, 'devices': dict(devices),
                     'short_endpoints': sum(kinds[kind] for kind in _SHORT), 'compute': compute, 'template': digest,
                     'islands': options['islands'], 'density': options['density']})
    totals = {key: sum(row['devices'].get(key, 0) for row in rows) for key in _COMPUTE}
    if totals != FACTORY_DEVICES:
        raise ValueError(f'正式基线器件数不符：{totals}')
    pairing, links = _short_links(geometry)
    partition = _partition(rows, links)
    modules = {name: _count_boards([r for r in rows if r['module'] == name]) |
               {'generator': _GENERATORS.get(name, 'ported_factory.assemble')} for name in sheet['components']}
    regions = {}
    for name in _GROUPS:
        region_rows = [r for r in rows if r['region'] == name]
        regions[name] = _count_boards(region_rows) | {
            'planned_3x3_boards': sum(p['region'] == name for p in partition),
            'short_pairs_leaving_region': sum((rows[link['from']]['region'] == name) !=
                                             (rows[link['to']]['region'] == name) for link in links),
        }
    return {'blueprint': str(path), 'native_devices': totals, 'native_compute_total': sum(totals.values()),
            'devices_assigned_to_module_and_exact_template': sum(r['compute'] for r in rows if r['template']),
            'modules': modules, 'regions': regions, 'boards': rows, 'native_templates': templates,
            'source_template_trace': inventory(), 'target_platform_count': _PLATFORM_TARGET,
            'provisional_partitions': partition, 'physical_short_pairing': dict(pairing),
            'seconds': perf_counter() - start,
            'evidence': {
                'physical_template': '以原生平台内建筑坐标、朝向、配置和线路严格归类，模板包括仅出现一次的实例。',
                'method_source': '原生模板归类覆盖全部器件。Python 方法与每个原生实例的对应只在另附源模型中可追溯。',
                'board_budgets': '按器件量分给区域，再按生产成图顺序分装原生实例，板缝待重排。',
                'seams': '按现图精确短距配对统计各分板的直接切边及经过未分配中继的边，保留同一信号的多次跨板。'
                         '候选布局所需的独立信号数须在消除旧走廊和重划边界后复算。',
            }}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--native', action='store_true', help='另对账正式成图并生成逐板分区预算')
    parser.add_argument('--blueprint', default=DEFAULT_BLUEPRINT, help='四象限五层正式基线蓝图路径')
    parser.add_argument('--output', type=Path, help='盘点 JSON 写入此文件，默认打印全量结果')
    options = parser.parse_args()
    data = native_inventory(options.blueprint) if options.native else inventory()
    encoded = json.dumps(data, ensure_ascii=False, indent=2) + '\n'
    if options.output is None:
        print(encoded, end='')
    else:
        options.output.parent.mkdir(parents=True, exist_ok=True)
        options.output.write_text(encoded, encoding='utf-8')
        print(options.output)


if __name__ == '__main__':
    main()
