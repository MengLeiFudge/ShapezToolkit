// 网页主体：加载、预览、编辑、导出。几何尺度只影响显示，导出始终是原始数据。

const LAYER_HEIGHT = 1.3;
const CHUNK_SPAN = 16;
const HISTORY_LIMIT = 80;

const FOUNDATION_CELLS = {
  Foundation_1x1: [[0, 0]],
  Foundation_1x2: [[0, 0], [0, 1]],
  Foundation_1x3: [[0, 0], [0, 1], [0, 2]],
  Foundation_1x4: [[0, 0], [0, 1], [0, 2], [0, 3]],
  Foundation_2x2: [[0, 0], [1, 0], [0, 1], [1, 1]],
  Foundation_2x3: [[0, 0], [1, 0], [0, 1], [1, 1], [0, 2], [1, 2]],
  Foundation_2x4: [[0, 0], [1, 0], [0, 1], [1, 1], [0, 2], [1, 2], [0, 3], [1, 3]],
  Foundation_3x3: [
    [0, 0], [1, 0], [2, 0], [0, 1], [1, 1], [2, 1], [0, 2], [1, 2], [2, 2],
  ],
  Foundation_L3: [[0, 0], [0, 1], [1, 1]],
  Foundation_T4: [[0, 0], [1, 0], [2, 0], [1, 1]],
  Foundation_C5: [[1, 0], [0, 1], [1, 1], [2, 1], [1, 2]],
};

const PLACEHOLDER_TINT = {
  Rail: [0.55, 0.62, 0.75],
  SpaceBelt: [0.35, 0.65, 0.85],
  SpacePipe: [0.4, 0.8, 0.65],
  Train: [0.85, 0.6, 0.35],
  default: [0.75, 0.45, 0.45],
};

const state = {
  source: null,
  blueprint: null,
  steps: [],
  kind: 'Island',
  selected: null,
  selectionList: null,
  history: [],
  future: [],
  renderer: null,
  index: null,
  palette: [],
  filter: '',
  message: '',
};

const dom = {};

function boot() {
  for (const id of ['canvas', 'status', 'file', 'open', 'export', 'undo', 'redo', 'list', 'inspector', 'report', 'search', 'problems', 'palette']) {
    dom[id] = document.getElementById(id);
  }
  dom.open.addEventListener('click', openWithPicker);
  dom.folder.addEventListener('click', pickBlueprintFolder);
  dom.file.addEventListener('change', (event) => {
    const file = event.target.files?.[0];
    if (file) loadFile(file);
  });
  dom.export.addEventListener('click', exportBlueprint);
  dom.undo.addEventListener('click', () => applyHistory(-1));
  dom.redo.addEventListener('click', () => applyHistory(1));
  dom.search.addEventListener('input', () => {
    state.filter = dom.search.value.trim().toLowerCase();
    renderList();
  });
  for (const type of ['dragover', 'drop']) {
    window.addEventListener(type, (event) => event.preventDefault());
  }
  window.addEventListener('drop', (event) => {
    const file = event.dataTransfer?.files?.[0];
    if (file) loadFile(file);
  });
  window.addEventListener('keydown', onKeyDown);
  window.addEventListener('resize', paint);
  new ResizeObserver(paint).observe(dom.canvas);
  restoreBlueprintFolder();
}

// ── 打开对话框的起始目录 ───────────────────────────────────────
// 浏览器不允许指定 <input type=file> 的起始目录，只有文件系统访问 API 的
// showOpenFilePicker 能接受一个目录句柄。所以先让用户选一次蓝图目录，
// 记在内存里并用 IndexedDB 尝试持久化，之后每次打开都停在那里。

const DIR_DB = 'shapez-toolkit-handles';
let blueprintDir = null;

async function restoreBlueprintFolder() {
  blueprintDir = (await idbGet('blueprint-dir')) || null;
  if (!blueprintDir) return;
  try {
    const state = await blueprintDir.queryPermission({ mode: 'read' });
    setStatus(state === 'granted' ? `蓝图目录：${blueprintDir.name}` : `蓝图目录：${blueprintDir.name}（首次使用需确认）`);
  } catch {
    blueprintDir = null;
  }
}

async function pickBlueprintFolder() {
  if (!window.showDirectoryPicker) {
    setStatus('这个浏览器不支持选目录，直接用「打开蓝图」就行');
    return;
  }
  try {
    blueprintDir = await window.showDirectoryPicker({ id: 'blueprint', mode: 'read' });
    await idbSet('blueprint-dir', blueprintDir);
    setStatus(`蓝图目录已记住：${blueprintDir.name}`);
  } catch (error) {
    if (error.name !== 'AbortError') setStatus(`选目录失败：${error.message}`);
  }
}

async function openWithPicker() {
  if (!window.showOpenFilePicker) {
    dom.file.click();
    return;
  }
  // 第一次打开时先问一次蓝图目录，之后对话框都从这里起步。
  if (!blueprintDir && window.showDirectoryPicker) {
    try {
      blueprintDir = await window.showDirectoryPicker({ id: 'blueprint', mode: 'read' });
      await idbSet('blueprint-dir', blueprintDir);
    } catch (error) {
      if (error.name === 'AbortError') {
        dom.file.click();
        return;
      }
    }
  }
  try {
    if (blueprintDir) {
      const permission = await blueprintDir.queryPermission({ mode: 'read' });
      if (permission !== 'granted' && (await blueprintDir.requestPermission({ mode: 'read' })) !== 'granted') {
        blueprintDir = null;
      }
    }
    const [handle] = await window.showOpenFilePicker({
      multiple: false,
      startIn: blueprintDir || undefined,
      types: [{ description: 'Shapez 2 蓝图', accept: { 'application/octet-stream': ['.spz2bp'] } }],
    });
    if (handle) await loadFile(await handle.getFile());
  } catch (error) {
    if (error.name === 'AbortError') return;
    if (error.name === 'SecurityError' || error.name === 'TypeError') {
      dom.file.click();
      return;
    }
    setStatus(`打开失败：${error.message}`);
  }
}

function idbOpen() {
  return new Promise((resolve, reject) => {
    const request = indexedDB.open(DIR_DB, 1);
    request.onupgradeneeded = () => request.result.createObjectStore('handles');
    request.onsuccess = () => resolve(request.result);
    request.onerror = () => reject(request.error);
  });
}

async function idbGet(key) {
  try {
    const database = await idbOpen();
    return await new Promise((resolve, reject) => {
      const request = database.transaction('handles', 'readonly').objectStore('handles').get(key);
      request.onsuccess = () => resolve(request.result || null);
      request.onerror = () => reject(request.error);
    });
  } catch {
    return null;
  }
}

async function idbSet(key, value) {
  try {
    const database = await idbOpen();
    await new Promise((resolve, reject) => {
      const request = database.transaction('handles', 'readwrite').objectStore('handles').put(value, key);
      request.onsuccess = () => resolve();
      request.onerror = () => reject(request.error);
    });
  } catch {
    // file:// 下 IndexedDB 可能不可用，那就只在这次会话里记住目录。
  }
}

function setStatus(text) {
  state.message = text;
  dom.status.textContent = text;
}

async function loadFile(file) {
  try {
    setStatus(`读取 ${file.name}…`);
    const text = await file.text();
    const decoded = await decodeBlueprint(text);
    const { blueprint, steps } = await upgradeBlueprint(decoded);
    state.source = file.name;
    state.blueprint = blueprint;
    state.steps = steps;
    state.kind = blueprint.document.BP?.$type || 'Island';
    state.selected = null;
    state.selectionList = null;
    state.history = [];
    state.future = [];
    await ensureRenderer();
    state.palette = buildPalette();
    renderAll();
    setStatus(`${file.name}：V ${blueprint.document.V} / 封装 ${blueprint.formatVersion}，${entries().length} 条`);
  } catch (error) {
    console.error(error);
    setStatus(`打不开：${error.message}`);
  }
}

async function ensureRenderer() {
  if (state.renderer) return;
  const index = MODEL_INDEX;
  state.index = index;
  const blob = await gunzip(base64ToBytes(MODEL_BLOB_GZIP));
  state.renderer = new Renderer(dom.canvas, blob, index);
  installCameraControls();
}

function base64ToBytes(text) {
  const binary = atob(text);
  const bytes = new Uint8Array(binary.length);
  for (let index = 0; index < binary.length; index += 1) bytes[index] = binary.charCodeAt(index);
  return bytes;
}

function body() {
  return state.blueprint?.document?.BP || {};
}

function entries() {
  return Array.isArray(body().Entries) ? body().Entries.filter((entry) => entry && typeof entry === 'object') : [];
}

function modelFor(id, layer) {
  const index = state.index;
  const direct = index.buildings[id];
  if (direct) return direct.layers ? direct.layers[Math.min(layer, direct.layers.length - 1)] || direct.base : direct.base;
  for (const [prefix, suffix] of [['SpaceBelt_', 'InternalVariant'], ['SpacePipe_', 'InternalVariant'], ['Rail_', 'InternalVariant']]) {
    if (id.startsWith(prefix)) {
      const candidate = id.slice(prefix.length) + suffix;
      const found = index.buildings[candidate];
      if (found) return found.layers ? found.layers[Math.min(layer, found.layers.length - 1)] || found.base : found.base;
    }
  }
  return null;
}

function placeholderTint(id) {
  for (const [prefix, tint] of Object.entries(PLACEHOLDER_TINT)) {
    if (id.includes(prefix)) return tint;
  }
  return PLACEHOLDER_TINT.default;
}

function foundationCells(id) {
  const flipped = id.endsWith('_Flipped');
  const base = flipped ? id.slice(0, -8) : id;
  const cells = FOUNDATION_CELLS[base];
  if (!cells) return null;
  return flipped ? cells.map(([x, y]) => [-x, y]) : cells;
}

function rotate2d(x, y, quarter) {
  let point = [x, y];
  for (let step = 0; step < ((quarter % 4) + 4) % 4; step += 1) point = [-point[1], point[0]];
  return point;
}

function buildScene() {
  const items = [];
  const list = entries();
  const pushBox = (center, scale, radius, id, tint, alpha) => {
    items.push({
      model: null,
      center,
      radius,
      tint: tint || placeholderTint(id || ''),
      alpha: alpha ?? 1,
      scale,
      matrix: composeMatrix(center, 0, scale),
      id,
    });
  };

  if (state.kind === 'Building') {
    list.forEach((entry, index) => {
      const model = modelFor(entry.T, entry.L || 0);
      const center = [number(entry.X), (entry.L || 0) * LAYER_HEIGHT, number(entry.Y)];
      items.push(instanceFor(model, center, entry.R || 0, entry.T, index, 1));
    });
    return items;
  }

  list.forEach((entry, index) => {
    const baseY = number(entry.Z) * LAYER_HEIGHT;
    const center = [number(entry.X) * CHUNK_SPAN + CHUNK_SPAN / 2, baseY, number(entry.Y) * CHUNK_SPAN + CHUNK_SPAN / 2];
    const cells = foundationCells(String(entry.T));
    if (cells) {
      for (const [cx, cy] of cells) {
        const [dx, dy] = rotate2d(cx, cy, entry.R || 0);
        pushBox(
          [center[0] + dx * CHUNK_SPAN, baseY, center[2] + dy * CHUNK_SPAN],
          [CHUNK_SPAN, 1, CHUNK_SPAN],
          CHUNK_SPAN * 0.72,
          entry.T,
          [0.42, 0.46, 0.52],
          1,
        );
      }
    } else {
      const model = modelFor(String(entry.T), number(entry.Z));
      items.push(instanceFor(model, center, entry.R || 0, entry.T, index, CHUNK_SPAN * 0.72));
    }
    const nested = entry.B?.Entries;
    if (Array.isArray(nested)) {
      nested.forEach((building, buildingIndex) => {
        if (!building || typeof building !== 'object') return;
        const rel = rotate2d(number(building.X) - CHUNK_SPAN / 2, number(building.Y) - CHUNK_SPAN / 2, entry.R || 0);
        const position = [center[0] + rel[0], baseY + number(building.L) * LAYER_HEIGHT, center[2] + rel[1]];
        const model = modelFor(String(building.T), number(building.L));
        const item = instanceFor(model, position, number(building.R || 0) + number(entry.R || 0), building.T, index, 1.6);
        item.nestedIndex = buildingIndex;
        items.push(item);
      });
    }
  });
  return items;
}

function instanceFor(model, center, rotation, id, entryIndex, radius) {
  const yaw = Math.PI - rotation * (Math.PI / 2);
  return {
    model,
    center,
    radius,
    tint: model ? [1, 1, 1] : placeholderTint(String(id)),
    scale: 1,
    matrix: composeMatrix(center, yaw, 1),
    id,
    entryIndex,
  };
}

function number(value) {
  return typeof value === 'number' ? value : 0;
}

function paint() {
  if (!state.renderer) return;
  state.renderer.setInstances(sceneCache);
  state.renderer.render();
}

let sceneCache = [];

function renderAll() {
  sceneCache = buildScene();
  state.renderer?.setInstances(sceneCache);
  renderList();
  renderInspector();
  renderReport();
  renderProblems();
  paint();
}

function renderList() {
  const list = entries();
  const filter = state.filter;
  const rows = [];
  list.forEach((entry, index) => {
    const name = String(entry.T || '');
    if (filter && !name.toLowerCase().includes(filter)) return;
    const selected = state.selected === entry;
    rows.push(
      `<li class="${selected ? 'selected' : ''}" data-index="${index}">` +
        `<span class="tag">${escapeHtml(name)}</span>` +
        `<span class="coords">${number(entry.X)}, ${number(entry.Y)}, ${number(entry.Z ?? entry.L)}</span>` +
        `</li>`,
    );
  });
  dom.list.innerHTML = rows.length ? rows.join('') : '<li class="empty">没有条目</li>';
  for (const item of dom.list.querySelectorAll('li[data-index]')) {
    item.addEventListener('click', () => {
      const index = Number(item.dataset.index);
      selectEntry(list[index], list);
    });
  }
}

function selectEntry(entry, list) {
  state.selected = entry || null;
  state.selectionList = list || entries();
  renderList();
  renderInspector();
  paint();
}

function renderInspector() {
  const entry = state.selected;
  if (!entry) {
    dom.inspector.innerHTML = '<p class="hint">在画布或列表里点一个条目</p>';
    return;
  }
  const isBuilding = state.kind === 'Building' || !('Z' in entry) && 'L' in entry;
  const layerKey = state.kind === 'Building' ? 'L' : 'Z';
  dom.inspector.innerHTML = `
    <div class="row"><span>类型</span><code>${escapeHtml(String(entry.T))}</code></div>
    <div class="row"><span>X</span><input type="number" id="field-x" value="${number(entry.X)}"></div>
    <div class="row"><span>Y</span><input type="number" id="field-y" value="${number(entry.Y)}"></div>
    <div class="row"><span>${layerKey === 'Z' ? '层 Z' : '层 L'}</span><input type="number" id="field-layer" value="${number(entry[layerKey])}"></div>
    <div class="row"><span>旋转 R</span><input type="number" id="field-r" value="${number(entry.R)}" min="0" max="3"></div>
    <div class="row buttons">
      <button data-action="rot-">↺</button><button data-action="rot+">↻</button>
      <button data-action="layer-">层 −</button><button data-action="layer+">层 +</button>
      <button data-action="delete" class="danger">删除</button>
    </div>
    <p class="hint">方向键移动 · Q/E 旋转 · [ ] 换层 · Delete 删除</p>`;
  const bind = (id, key, transform = Number) => {
    const element = document.getElementById(id);
    if (!element) return;
    element.addEventListener('change', () => {
      pushHistory();
      entry[key] = transform(element.value);
      renderAll();
    });
  };
  bind('field-x', 'X');
  bind('field-y', 'Y');
  bind('field-layer', layerKey);
  bind('field-r', 'R');
  for (const button of dom.inspector.querySelectorAll('button[data-action]')) {
    button.addEventListener('click', () => {
      const action = button.dataset.action;
      pushHistory();
      if (action === 'delete') {
        const list = state.selectionList || entries();
        const index = list.indexOf(entry);
        if (index >= 0) list.splice(index, 1);
        state.selected = null;
      } else if (action === 'rot-') entry.R = ((number(entry.R) + 3) % 4);
      else if (action === 'rot+') entry.R = ((number(entry.R) + 1) % 4);
      else if (action === 'layer-') entry[layerKey] = Math.max(0, number(entry[layerKey]) - 1);
      else if (action === 'layer+') entry[layerKey] = number(entry[layerKey]) + 1;
      renderAll();
    });
  }
}

function renderReport() {
  if (!state.steps.length) {
    dom.report.innerHTML = '<p class="hint">还没打开蓝图</p>';
    return;
  }
  const rows = state.steps
    .filter((step) => step.status !== 'skipped')
    .map((step) => `<li class="status-${step.status}"><b>${escapeHtml(step.name)}</b>${escapeHtml(step.detail || '')}</li>`);
  dom.report.innerHTML = rows.length ? `<ul>${rows.join('')}</ul>` : '<p class="hint">没有需要改的内容</p>';
}

function renderProblems() {
  const found = validate();
  dom.problems.innerHTML = found.length
    ? `<ul>${found.slice(0, 30).map((item) => `<li>${escapeHtml(item)}</li>`).join('')}</ul>`
    : '<p class="hint">没有发现冲突</p>';
}

function validate() {
  const issues = [];
  const list = entries();
  if (state.kind === 'Island') {
    const seen = new Map();
    for (const entry of list) {
      const cells = foundationCells(String(entry.T)) || [[0, 0]];
      for (const [cx, cy] of cells) {
        const [dx, dy] = rotate2d(cx, cy, entry.R || 0);
        const key = `${number(entry.X) + dx},${number(entry.Y) + dy},${number(entry.Z)}`;
        if (seen.has(key)) issues.push(`区块 ${key} 被两个岛占用：${seen.get(key)} 与 ${entry.T}`);
        else seen.set(key, String(entry.T));
      }
    }
  }
  for (const entry of list) {
    const nested = entry.B?.Entries;
    if (!Array.isArray(nested)) continue;
    const occupied = new Map();
    for (const building of nested) {
      const key = `${number(building.X)},${number(building.Y)},${number(building.L)}`;
      if (occupied.has(key)) issues.push(`岛 (${number(entry.X)}, ${number(entry.Y)}) 内 ${key} 重叠：${occupied.get(key)} 与 ${building.T}`);
      else occupied.set(key, String(building.T));
    }
  }
  return issues;
}

function pushHistory() {
  if (!state.blueprint) return;
  state.history.push(JSON.stringify(state.blueprint.document));
  if (state.history.length > HISTORY_LIMIT) state.history.shift();
  state.future = [];
}

function applyHistory(direction) {
  const from = direction < 0 ? state.history : state.future;
  const to = direction < 0 ? state.future : state.history;
  if (!from.length) return;
  to.push(JSON.stringify(state.blueprint.document));
  state.blueprint.document = JSON.parse(from.pop());
  state.selected = null;
  renderAll();
}

async function exportBlueprint() {
  if (!state.blueprint) return;
  try {
    const text = await encodeBlueprint(state.blueprint);
    const blob = new Blob([text], { type: 'text/plain' });
    const link = document.createElement('a');
    link.href = URL.createObjectURL(blob);
    link.download = `${(state.source || 'blueprint').replace(/\.(spz2bp|txt)$/i, '')}-V${state.blueprint.document.V}.spz2bp`;
    link.click();
    URL.revokeObjectURL(link.href);
    setStatus(`已导出 ${link.download}`);
  } catch (error) {
    setStatus(`导出失败：${error.message}`);
  }
}

function buildPalette() {
  const ids = Object.keys(state.index.buildings).sort();
  dom.palette.innerHTML = ['<option value="">放置模式：关</option>']
    .concat(ids.map((id) => `<option value="${escapeHtml(id)}">${escapeHtml(id)}</option>`))
    .join('');
  return ids;
}

function installCameraControls() {
  const canvas = dom.canvas;
  let dragging = null;
  canvas.addEventListener('contextmenu', (event) => event.preventDefault());
  canvas.addEventListener('pointerdown', (event) => {
    canvas.setPointerCapture(event.pointerId);
    dragging = { x: event.clientX, y: event.clientY, button: event.button, moved: false };
  });
  canvas.addEventListener('pointermove', (event) => {
    if (!dragging) return;
    const dx = event.clientX - dragging.x;
    const dy = event.clientY - dragging.y;
    if (Math.abs(dx) + Math.abs(dy) > 3) dragging.moved = true;
    const camera = state.renderer.camera;
    if (dragging.button === 0 && !event.shiftKey) {
      camera.yaw -= dx * 0.008;
      camera.pitch = Math.min(Math.max(camera.pitch + dy * 0.006, 0.08), 1.5);
    } else {
      const scale = camera.distance * 0.0016;
      const cos = Math.cos(camera.yaw);
      const sin = Math.sin(camera.yaw);
      camera.target[0] -= (dx * cos - dy * sin) * scale;
      camera.target[2] += (dx * sin + dy * cos) * scale;
    }
    dragging.x = event.clientX;
    dragging.y = event.clientY;
    paint();
  });
  canvas.addEventListener('pointerup', (event) => {
    const wasDrag = dragging?.moved;
    dragging = null;
    if (wasDrag || event.button !== 0) return;
    if (dom.palette.value && placeFromPalette(event.clientX, event.clientY)) return;
    const hit = state.renderer.pick(event.clientX, event.clientY);
    if (hit && hit.entryIndex !== undefined) selectEntry(entries()[hit.entryIndex], entries());
    else selectEntry(null);
  });
  canvas.addEventListener('wheel', (event) => {
    event.preventDefault();
    const camera = state.renderer.camera;
    camera.distance = Math.min(Math.max(camera.distance * (1 + event.deltaY * 0.0012), 3), 1200);
    paint();
  }, { passive: false });
}

// 放置：把面板里选中的建筑放到鼠标指到的格子。
function placeFromPalette(clientX, clientY) {
  if (!state.blueprint) return false;
  const layer = number(state.selected?.[state.kind === 'Building' ? 'L' : 'Z']);
  const point = state.renderer.groundPoint(clientX, clientY, layer * LAYER_HEIGHT);
  if (!point) return false;
  pushHistory();
  const list = entries();
  if (state.kind === 'Building') {
    list.push({ X: Math.round(point[0]), Y: Math.round(point[2]), L: layer, R: 0, T: dom.palette.value });
  } else {
    list.push({
      X: Math.floor(point[0] / CHUNK_SPAN),
      Y: Math.floor(point[2] / CHUNK_SPAN),
      Z: layer,
      R: 0,
      T: dom.palette.value,
    });
  }
  if (!Array.isArray(body().Entries)) body().Entries = list;
  state.selected = list[list.length - 1];
  state.selectionList = list;
  renderAll();
  setStatus(`已放置 ${dom.palette.value}`);
  return true;
}

function onKeyDown(event) {
  if (!state.selected || event.target instanceof HTMLInputElement) return;
  const entry = state.selected;
  const layerKey = state.kind === 'Building' ? 'L' : 'Z';
  const handlers = {
    ArrowLeft: () => { entry.X = number(entry.X) - 1; },
    ArrowRight: () => { entry.X = number(entry.X) + 1; },
    ArrowUp: () => { entry.Y = number(entry.Y) - 1; },
    ArrowDown: () => { entry.Y = number(entry.Y) + 1; },
    q: () => { entry.R = (number(entry.R) + 3) % 4; },
    e: () => { entry.R = (number(entry.R) + 1) % 4; },
    '[': () => { entry[layerKey] = Math.max(0, number(entry[layerKey]) - 1); },
    ']': () => { entry[layerKey] = number(entry[layerKey]) + 1; },
  };
  if (event.key === 'f' || event.key === 'F') {
    state.renderer.frame();
    paint();
    return;
  }
  if (event.key === 'Delete' || event.key === 'Backspace') {
    pushHistory();
    const list = state.selectionList || entries();
    const index = list.indexOf(entry);
    if (index >= 0) list.splice(index, 1);
    state.selected = null;
    renderAll();
    event.preventDefault();
    return;
  }
  const handler = handlers[event.key] || handlers[event.key.toLowerCase?.()];
  if (!handler) return;
  event.preventDefault();
  pushHistory();
  handler();
  renderAll();
}

function escapeHtml(text) {
  return String(text).replace(/[&<>"]/g, (char) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[char]);
}

boot();
