// 版本升级链：与 Python 侧 upgrade.py / tunnels.py / legacy.py 同源，规则来自 data/migration.json。
// 目标固定为本机最新版（V 1138 / 封装 5），不提供选择。

const UpgradeError = typeof BlueprintError === 'undefined' ? Error : BlueprintError;

function localReadCustomData(blueprint) {
  if (!blueprint.customData) return [];
  try {
    const items = JSON.parse(blueprint.customData);
    return Array.isArray(items) ? items : [];
  } catch {
    return [];
  }
}

function localBuildCustomData(items) {
  return items.length ? JSON.stringify(items) : '';
}

const RULES = typeof MIGRATION_RULES === 'undefined' ? null : MIGRATION_RULES;

const TARGET_VERSION = RULES.target.document_version;
const TARGET_FORMAT = RULES.target.format_version;
const ICON_TYPE = RULES.icon.type;

const NODE_FAMILIES = {
  Layout_RailNode: ['Rail', 0],
  Layout_SpaceBeltNode: ['SpaceBelt', 1],
  Layout_SpacePipeNode: ['SpacePipe', 1],
};
const NEIGHBOUR_PREFIXES = {
  Rail: ['Rail_', 'Layout_Train'],
  SpaceBelt: ['SpaceBelt_', 'Layout_SpaceBeltTunnel'],
  SpacePipe: ['SpacePipe_', 'Layout_SpacePipeTunnel'],
};
const PAIR_SHAPES = {
  _Forward: [[2, 0]],
  _LeftTurn: [[2, 3]],
  _RightTurn: [[2, 1]],
  _LeftFwdSplitter: [[2, 3], [2, 0]],
  _RightFwdSplitter: [[2, 0], [2, 1]],
  _YSplitter: [[2, 3], [2, 1]],
  _LeftFwdMerger: [[2, 0], [1, 0]],
  _RightFwdMerger: [[2, 0], [3, 0]],
  _YMerger: [[3, 0], [1, 0]],
  _TripleSplitter: [[2, 3], [2, 0], [2, 1]],
  _TripleMerger: [[2, 0], [3, 0], [1, 0]],
};
const RAIL_CONNECTOR_ORDER = {
  _Forward: [2, 0],
  _LeftTurn: [2, 3],
  _RightTurn: [2, 1],
  _LeftFwdSplitter: [2, 0, 3],
  _RightFwdSplitter: [2, 0, 1],
  _YSplitter: [2, 1, 3],
  _LeftFwdMerger: [2, 3, 0],
  _RightFwdMerger: [2, 1, 0],
  _YMerger: [3, 1, 0],
  _TripleSplitter: [2, 0, 1, 3],
  _TripleMerger: [1, 2, 3, 0],
};
const SHAPES = {
  _Forward: [2, 0],
  _LeftTurn: [2, 3],
  _RightTurn: [2, 1],
  _LeftFwdSplitter: [2, 3, 0],
  _RightFwdSplitter: [2, 0, 1],
  _YSplitter: [2, 3, 1],
  _LeftFwdMerger: [2, 1, 0],
  _RightFwdMerger: [2, 3, 0],
  _YMerger: [3, 1, 0],
  _TripleSplitter: [2, 3, 0, 1],
  _TripleMerger: [2, 3, 1, 0],
};
const SHAPE_PREFERENCE = [
  '_Forward', '_LeftTurn', '_RightTurn', '_LeftFwdSplitter', '_RightFwdSplitter',
  '_YSplitter', '_LeftFwdMerger', '_YMerger', '_TripleSplitter',
];
const DIRECTION_STEP = { 0: [1, 0], 1: [0, 1], 2: [-1, 0], 3: [0, -1] };
const DIRECTION_VECTOR = DIRECTION_STEP;
const DIRECTION_AFFIX = { 0: 'Forward', 1: 'Right', 2: 'Backward', 3: 'Left' };
const TUNNEL_SUFFIXES = {
  Layout_SpaceBeltTunnel_Entrance: ['SpaceBelt', 'entrance'],
  Layout_SpaceBeltTunnel_Exit: ['SpaceBelt', 'exit'],
  Layout_SpacePipeTunnel_Entrance: ['SpacePipe', 'entrance'],
  Layout_SpacePipeTunnel_Exit: ['SpacePipe', 'exit'],
};
const SPACE_PATH_FLAG = 20;
const RAIL_FLAG = 10;
const RAIL_COLOR_COUNT = 7;
const ALL_RAIL_COLORS = (1 << RAIL_COLOR_COUNT) - 1;
const PRODUCER_PREFIX = 'Layout_TrainProducer_';
const PRODUCER_OFFSET_GATE = 1117;
const STATE_DROP_GATE = 1138;
const SIGNAL_RECEIVER_PREFIX = 'ControlledSignalReceiverInternalVariant';
const SIGNAL_RECEIVER_GATE = 1102;
const EXCHANGE_FILTER_GATE = 1131;
const EXCHANGE_FILTER_INTRODUCED = 1116;
const EXCHANGE_FILTER_HOSTS = ['Loader', 'Unloader', 'Transfer'];
const LAYER_GATE = 1106;
const BLOB_INT = 4;

function entriesOf(body) {
  return Array.isArray(body?.Entries) ? body.Entries.filter((item) => item && typeof item === 'object') : [];
}

function bodiesOf(body) {
  const list = [body];
  for (const entry of entriesOf(body)) {
    if (entry.B && typeof entry.B === 'object') list.push(entry.B);
  }
  return list;
}

function coord(entry, key) {
  const value = entry?.[key];
  return typeof value === 'number' ? value : 0;
}

function blobDecode(text) {
  if (typeof text !== 'string' || !text) return null;
  try {
    const binary = atob(text.replace(/-/g, '+').replace(/_/g, '/').padEnd(Math.ceil(text.length / 4) * 4, '='));
    const bytes = new Uint8Array(binary.length);
    for (let index = 0; index < binary.length; index += 1) bytes[index] = binary.charCodeAt(index);
    return bytes;
  } catch {
    return null;
  }
}

function blobEncode(bytes) {
  let text = '';
  for (const byte of bytes) text += String.fromCharCode(byte);
  return btoa(text).replace(/=+$/, '');
}

function readInt32(bytes, offset) {
  return bytes[offset] | (bytes[offset + 1] << 8) | (bytes[offset + 2] << 16) | (bytes[offset + 3] << 24);
}

function writeInt32(value) {
  return [value & 255, (value >> 8) & 255, (value >> 16) & 255, (value >>> 24) & 255];
}

// ── 节点网换网格岛 ─────────────────────────────────────────────

function connectionList(entry) {
  const payload = blobDecode(entry.C);
  if (!payload || payload.length < 2) return [];
  const flag = payload[0];
  let stride;
  let hasMask = false;
  if (flag === SPACE_PATH_FLAG) stride = 2;
  else if (flag === RAIL_FLAG) {
    stride = 2 + BLOB_INT;
    hasMask = true;
  } else return [];
  const count = payload[1];
  if (payload.length !== 2 + stride * count) return [];
  const result = [];
  for (let index = 0; index < count; index += 1) {
    const base = 2 + stride * index;
    result.push([payload[base], payload[base + 1], hasMask ? readInt32(payload, base + 2) : null]);
  }
  return result;
}

function matchPairs(pairs) {
  const key = pairs.map((pair) => pair.join(',')).sort().join(';');
  for (const [suffix, pattern] of Object.entries(PAIR_SHAPES)) {
    if (pattern.length !== pairs.length) continue;
    for (let rotation = 0; rotation < 4; rotation += 1) {
      const rotated = pattern
        .map(([src, dst]) => [(src + rotation) % 4, (dst + rotation) % 4].join(','))
        .sort()
        .join(';');
      if (rotated === key) return [suffix, rotation];
    }
  }
  return null;
}

function neighbourSides(entry, entries, prefix) {
  const x = coord(entry, 'X');
  const y = coord(entry, 'Y');
  const layer = entry.Z;
  const sides = new Set();
  for (const [direction, [dx, dy]] of Object.entries(DIRECTION_STEP)) {
    for (const other of entries) {
      if (other === entry) continue;
      if (coord(other, 'X') !== x + dx || coord(other, 'Y') !== y + dy) continue;
      if (other.Z !== layer) continue;
      const name = other.T;
      if (typeof name !== 'string') continue;
      const accepted = NEIGHBOUR_PREFIXES[prefix];
      if (NODE_FAMILIES[name] || accepted.some((item) => name.startsWith(item))) {
        sides.add(Number(direction));
        break;
      }
    }
  }
  return [...sides];
}

function matchShape(sides) {
  const key = [...sides].sort().join(',');
  for (const suffix of SHAPE_PREFERENCE) {
    for (let rotation = 0; rotation < 4; rotation += 1) {
      const rotated = SHAPES[suffix].map((side) => (side - rotation + 4) % 4).sort().join(',');
      if (rotated === key) return [suffix, rotation];
    }
  }
  return null;
}

function railConfig(name, rotation, connections) {
  const masks = [];
  for (const side of RAIL_CONNECTOR_ORDER[name]) {
    const source = (side + rotation) % 4;
    let mask = 0;
    for (const [src, dst, laneMask] of connections) {
      if (laneMask && (src === source || dst === source)) mask |= laneMask;
    }
    masks.push(mask || ALL_RAIL_COLORS);
  }
  const bytes = [masks.length];
  for (const mask of masks) bytes.push(...writeInt32(mask));
  return blobEncode(Uint8Array.from(bytes));
}

function occupiedCells(entries) {
  const occupied = new Set();
  for (const entry of entries) {
    if (NODE_FAMILIES[entry.T]) continue;
    const x = coord(entry, 'X');
    const y = coord(entry, 'Y');
    const z = coord(entry, 'Z');
    occupied.add(`${x},${y},${z}`);
    if (String(entry.T).includes('_Lift')) {
      occupied.add(`${x},${y},${z + 1}`);
      occupied.add(`${x},${y},${z - 1}`);
    }
  }
  return occupied;
}

function migrateNodes(entries, counters) {
  if (!entries.some((entry) => NODE_FAMILIES[entry.T])) return { entries, notes: [], problems: [] };
  const notes = [];
  const problems = [];
  const occupied = occupiedCells(entries);
  const result = [];
  for (const entry of entries) {
    const family = NODE_FAMILIES[entry.T];
    if (!family) {
      result.push(entry);
      continue;
    }
    const [prefix, layer] = family;
    const connections = connectionList(entry);
    const pairs = connections.map(([src, dst]) => [src, dst]);
    let sides = [...new Set(pairs.flat())];
    if (!sides.length) sides = neighbourSides(entry, entries, prefix);
    if (!sides.length) {
      problems.push(`孤立节点 (${entry.X}, ${entry.Y}) 没有同网邻居，已丢弃`);
      continue;
    }
    let shape = pairs.length ? matchPairs(pairs) : null;
    if (!shape && !pairs.length) shape = matchShape(sides);
    if (!shape) {
      const shown = pairs.length ? pairs.map((pair) => `[${pair}]`).join('、') : sides.join('、');
      problems.push(`节点 (${entry.X}, ${entry.Y}) 的连线 ${shown} 在 1.2 没有对应岛，已丢弃`);
      continue;
    }
    const [name, rotation] = shape;
    if (occupied.has(`${coord(entry, 'X')},${coord(entry, 'Y')},${layer}`)) {
      problems.push(`节点 (${entry.X}, ${entry.Y}) 的目标区块已被其他条目占用，已丢弃`);
      continue;
    }
    const converted = { X: coord(entry, 'X'), Y: coord(entry, 'Y'), Z: layer, R: rotation, T: `${prefix}${name}` };
    if (prefix === 'Rail') converted.C = railConfig(name, rotation, connections);
    result.push(converted);
    counters.node = (counters.node || 0) + 1;
    if (!pairs.length) notes.push(`(${entry.X}, ${entry.Y}) 没有连线数据，按相邻面推的岛型，需实机确认`);
  }
  return { entries: result, notes, problems };
}

// ── 隧道换三层太空走线 ─────────────────────────────────────────

function axisOf(delta) {
  for (const [direction, [dx, dy]] of Object.entries(DIRECTION_VECTOR)) {
    const span = delta[0] * dx + delta[1] * dy;
    if (span <= 0) continue;
    if (dx * span === delta[0] && dy * span === delta[1]) return [Number(direction), span];
  }
  return [null, 0];
}

function routeTunnel(prefix, entrance, exitEntry, direction, span) {
  const affix = DIRECTION_AFFIX[direction];
  const [dx, dy] = DIRECTION_VECTOR[direction];
  const x = entrance.X;
  const y = entrance.Y;
  const entries = [{ X: x, Y: y, Z: 0, R: direction, T: `${prefix}_Lift1Up${affix}` }];
  const occupied = [`${x},${y},0`, `${x},${y},1`];
  for (let step = 1; step < span; step += 1) {
    const cell = [x + dx * step, y + dy * step];
    entries.push({ X: cell[0], Y: cell[1], Z: 1, R: direction, T: `${prefix}_Forward` });
    occupied.push(`${cell[0]},${cell[1]},1`);
  }
  entries.push({ X: exitEntry.X, Y: exitEntry.Y, Z: 1, R: direction, T: `${prefix}_Lift1Down${affix}` });
  occupied.push(`${exitEntry.X},${exitEntry.Y},1`, `${exitEntry.X},${exitEntry.Y},0`);
  return { entries, occupied };
}

function migrateTunnels(entries, version) {
  const tunnels = entries.filter((entry) => TUNNEL_SUFFIXES[entry.T]);
  if (!tunnels.length) return { entries, replacements: [], problems: [] };
  const occupied = new Set(
    entries.filter((entry) => !TUNNEL_SUFFIXES[entry.T]).map((entry) => `${coord(entry, 'X')},${coord(entry, 'Y')},${coord(entry, 'Z')}`),
  );
  const remaining = entries.filter((entry) => !TUNNEL_SUFFIXES[entry.T]);
  const replacements = [];
  const problems = [];
  const used = new Set();
  const singleLayer = typeof version === 'number' && version < LAYER_GATE;

  tunnels.forEach((entrance, index) => {
    if (used.has(index)) return;
    const [prefix, role] = TUNNEL_SUFFIXES[entrance.T];
    if (role !== 'entrance') {
      problems.push(`出口 (${entrance.X}, ${entrance.Y}) 没有配对的入口，原样保留`);
      remaining.push(entrance);
      return;
    }
    let best = null;
    tunnels.forEach((candidate, candidateIndex) => {
      if (candidateIndex === index || used.has(candidateIndex)) return;
      const family = TUNNEL_SUFFIXES[candidate.T];
      if (!family || family[0] !== prefix || family[1] !== 'exit') return;
      const [direction, span] = axisOf([coord(candidate, 'X') - coord(entrance, 'X'), coord(candidate, 'Y') - coord(entrance, 'Y')]);
      if (direction === null) return;
      if (!best || span < best[3]) best = [candidateIndex, candidate, direction, span];
    });
    if (!best) {
      problems.push(`入口 (${entrance.X}, ${entrance.Y}) 没有同轴的出口`);
      remaining.push(entrance);
      return;
    }
    const [exitIndex, exitEntry, direction, span] = best;
    const plan = routeTunnel(prefix, entrance, exitEntry, direction, span);
    const blocked = plan.occupied.filter((cell) => {
      if (!occupied.has(cell)) return false;
      if (singleLayer && Number(cell.split(',')[2]) > 0) return false;
      return true;
    });
    if (blocked.length) {
      problems.push(`入口 (${entrance.X}, ${entrance.Y}) 的替代走线要占用的区块已被其他岛占用：${blocked.slice(0, 3).join(' ')}`);
      remaining.push(entrance, exitEntry);
      used.add(exitIndex);
      return;
    }
    used.add(exitIndex);
    remaining.push(...plan.entries);
    plan.occupied.forEach((cell) => occupied.add(cell));
    replacements.push({ entrance, exit: exitEntry, direction, span, ids: plan.entries.map((entry) => entry.T) });
  });
  return { entries: remaining, replacements, problems };
}

// ── 生产器偏移、旧岛状态、配置改写 ─────────────────────────────

function rotateOffset(offset, rotation) {
  let [x, y] = offset;
  for (let step = 0; step < rotation % 4; step += 1) [x, y] = [-y, x];
  return [x, y];
}

function shiftProducers(entries, version, counters) {
  if (version >= PRODUCER_OFFSET_GATE) return;
  for (const entry of entries) {
    if (typeof entry.T !== 'string' || !entry.T.startsWith(PRODUCER_PREFIX)) continue;
    if (typeof entry.R !== 'number') continue;
    const [dx, dy] = rotateOffset([-1, 0], entry.R);
    entry.X = coord(entry, 'X') + dx;
    entry.Y = coord(entry, 'Y') + dy;
    counters.producer = (counters.producer || 0) + 1;
  }
}

function dropIslandState(entries, version, counters) {
  if (version >= STATE_DROP_GATE) return;
  for (const entry of entries) {
    if (entry.S) {
      delete entry.S;
      counters.state = (counters.state || 0) + 1;
    }
  }
}

function rewriteConfigs(entries, version, counters, notes) {
  for (const entry of entries) {
    const payload = blobDecode(entry.C);
    if (!payload || typeof entry.T !== 'string') continue;
    if (version < SIGNAL_RECEIVER_GATE && entry.T.startsWith(SIGNAL_RECEIVER_PREFIX)) {
      if (payload.length !== BLOB_INT + 1) {
        notes.push(`${entry.T} 的配置长度 ${payload.length} 不是旧的 5 字节布局，保持原样`);
        continue;
      }
      const index = readInt32(payload, 0);
      const valid = payload[BLOB_INT];
      const uid = (2 << 24) | (valid === 1 ? index : 0);
      entry.C = blobEncode(Uint8Array.from(writeInt32(uid)));
      counters.signal = (counters.signal || 0) + 1;
      continue;
    }
    const hosts = entry.T.startsWith('Layout_Train') && EXCHANGE_FILTER_HOSTS.some((host) => entry.T.includes(host));
    if (!hosts || version < EXCHANGE_FILTER_INTRODUCED || version >= EXCHANGE_FILTER_GATE) continue;
    if (payload.length < 2 * BLOB_INT || (payload.length - BLOB_INT) % BLOB_INT) continue;
    const count = readInt32(payload, 0);
    if (count < 1 || count > 8 || payload.length !== BLOB_INT * (count + 1)) continue;
    let mask = 0;
    let ok = true;
    for (let offset = 0; offset < count; offset += 1) {
      const layer = readInt32(payload, BLOB_INT * (offset + 1));
      if (layer < 0 || layer >= 32) {
        ok = false;
        break;
      }
      mask |= 1 << layer;
    }
    if (!ok) continue;
    entry.C = blobEncode(Uint8Array.from(writeInt32(mask)));
    counters.exchange = (counters.exchange || 0) + 1;
  }
}

// ── 主流程 ────────────────────────────────────────────────────

function migrateEntries(body, version, counters, renamed, islandLevel = true) {
  const renames = new Map(RULES.island_renames.map((rule) => [rule.old, [rule.new, rule.gate]]));
  const swaps = RULES.island_swaps.map((rule) => [rule.first, rule.second, rule.gate]);
  const zGate = RULES.island_entry_defaults.z_gate;
  const zValue = RULES.island_entry_defaults.z_value;
  for (const entry of entriesOf(body)) {
    const name = entry.T;
    if (islandLevel && typeof name === 'string') {
      if (renames.has(name) && version < renames.get(name)[1]) {
        entry.T = renames.get(name)[0];
        const key = `${name} → ${entry.T}`;
        renamed.set(key, (renamed.get(key) || 0) + 1);
      }
      for (const [first, second, gate] of swaps) {
        if (version < gate && entry.T === first) {
          entry.T = second;
          counters.swap = (counters.swap || 0) + 1;
          break;
        }
      }
    }
    if (islandLevel && !('Z' in entry) && version < zGate) {
      entry.Z = zValue;
      counters.z = (counters.z || 0) + 1;
    }
    if (typeof entry.L === 'number' && entry.L < 0) {
      entry.L = 0;
      counters.layer = (counters.layer || 0) + 1;
    }
    if ('C' in entry || entry.S) counters.configs = (counters.configs || 0) + 1;
    if (entry.B && typeof entry.B === 'object') migrateEntries(entry.B, version, counters, renamed, false);
  }
}

function stampVersions(body) {
  if (!body.$type) body.$type = entriesOf(body).some((entry) => 'B' in entry) ? 'Island' : 'Building';
  delete body.BinaryVersion;
  for (const nested of bodiesOf(body).slice(1)) {
    if (!nested.$type) nested.$type = 'Building';
    delete nested.BinaryVersion;
  }
}

async function upgradeBlueprint(source) {
  const version = source.document.V || 0;
  if (version > TARGET_VERSION) throw new UpgradeError(`蓝图版本 ${version} 高于本工具支持的 ${TARGET_VERSION}`);
  const document = JSON.parse(JSON.stringify(source.document));
  const body = document.BP;
  if (!body || typeof body !== 'object') throw new UpgradeError('蓝图缺少 BP 本体');
  const sourceKind = body.$type || (entriesOf(body).some((entry) => 'B' in entry || 'S' in entry) ? 'Island' : 'Building');
  const steps = [];
  const counters = {};
  const renamed = new Map();
  const notes = [];
  const problems = [];

  const add = (name, status, detail = '') => steps.push({ name, status, detail });

  // 图标搬进追加数据
  let items = localReadCustomData(source).filter((item) => !String(item?.Type || '').startsWith('BlueprintIcon'));
  const icon = body.Icon;
  let iconMoved = false;
  if (icon && typeof icon === 'object' && Array.isArray(icon.Data) && icon.Data.length) {
    items.push({ Type: ICON_TYPE, Content: JSON.stringify(icon) });
    iconMoved = true;
    counters.icon = 1;
  }
  delete body.Icon;
  for (const entry of entriesOf(body)) if (entry.B && typeof entry.B === 'object') delete entry.B.Icon;
  const customData = localBuildCustomData(items);

  migrateEntries(body, version, counters, renamed);

  // 隧道
  let tunnelCount = 0;
  const tunnelProblems = [];
  for (const node of bodiesOf(body)) {
    const list = entriesOf(node);
    if (!list.some((entry) => TUNNEL_SUFFIXES[entry.T])) continue;
    const result = migrateTunnels(list, version);
    if (Array.isArray(node.Entries)) node.Entries = result.entries;
    tunnelCount += result.replacements.length;
    tunnelProblems.push(...result.problems);
  }
  if (tunnelCount) add('space_tunnel', 'applied', `${tunnelCount} 处地下隧道改成升降段与 z=1 太空段`);
  if (tunnelProblems.length) add('space_tunnel', 'unsupported', tunnelProblems.slice(0, 4).join('；'));
  if (!tunnelCount && !tunnelProblems.length) add('space_tunnel', 'skipped', '没有旧版地下隧道');

  // 节点网、生产器、岛状态、配置
  for (const node of bodiesOf(body)) {
    const list = entriesOf(node);
    if (!list.length) continue;
    const result = migrateNodes(list, counters);
    if (result.entries !== list && Array.isArray(node.Entries)) node.Entries = result.entries;
    notes.push(...result.notes);
    problems.push(...result.problems);
    const current = entriesOf(node);
    shiftProducers(current, version, counters);
    dropIslandState(current, version, counters);
    rewriteConfigs(current, version, counters, notes);
  }

  stampVersions(body);
  document.V = TARGET_VERSION;

  // 报告
  add('format', source.formatVersion === TARGET_FORMAT ? 'skipped' : 'applied',
    source.formatVersion === TARGET_FORMAT ? `已是封装 ${TARGET_FORMAT}` : `封装 ${source.formatVersion} → ${TARGET_FORMAT}`);
  if (counters.icon || (customData !== source.customData)) add('icon', 'applied', iconMoved ? '内嵌图标搬到追加数据' : '清掉失效的图标条目');
  else add('icon', 'skipped', '没有内嵌图标');
  if (renamed.size) for (const [pair, count] of [...renamed.entries()].sort()) add('rename', 'applied', `${pair}（${count} 个）`);
  else add('rename', 'skipped', '没有需要改名的岛');
  if (counters.swap) add('swap', 'applied', `轨合并器左右互换 ${counters.swap} 个`);
  add('entry_z', counters.z ? 'applied' : 'skipped', counters.z ? `补齐缺失的 Z 字段：${counters.z} 个条目` : '条目已有层号');
  if (counters.layer) add('layer', 'applied', `负层号钳到 0：${counters.layer} 个条目`);
  add('version', 'applied', `V ${version} → ${TARGET_VERSION}`);
  if (counters.node) add('node_network', 'applied', `${counters.node} 个旧节点换成网格岛`);
  else add('node_network', 'skipped', '没有旧版节点网');
  if (problems.length) add('node_network', 'unsupported', problems.slice(0, 4).join('；'));
  add('producer_offset', counters.producer ? 'applied' : 'skipped',
    counters.producer ? `${counters.producer} 个列车生产器坐标后移一格` : '没有需要补偏移的生产器');
  add('island_state', counters.state ? 'applied' : 'skipped',
    counters.state ? `清空 ${counters.state} 个旧岛状态，交给游戏重建` : '没有旧岛状态');
  add('signal_channel', counters.signal ? 'applied' : 'skipped',
    counters.signal ? `${counters.signal} 个受控信号接收器的通道换成 uid` : '没有旧式通道配置');
  add('exchange_filter', counters.exchange ? 'applied' : 'skipped',
    counters.exchange ? `${counters.exchange} 个交换层筛选改成位掩码` : '没有旧式交换层筛选');
  if (notes.length) add('needs_review', 'unsupported', `${notes.length} 处按推测改写，需实机确认：${notes.slice(0, 3).join('；')}`);
  const gap = RULES.gaps.find((item) => item.id === 'legacy_island_config');
  if (gap && version <= gap.gate && sourceKind === 'Island' && entriesOf(body).some((entry) => 'C' in entry)) {
    add('legacy_island_config', 'unsupported', gap.detail);
  }

  return { blueprint: { document, formatVersion: TARGET_FORMAT, customData }, steps };
}

if (typeof module !== 'undefined') {
  module.exports = { upgradeBlueprint, TARGET_VERSION, TARGET_FORMAT };
}
