// 网页主体：预览与升级两块。几何尺度只影响显示，导出始终是原始数据。

const LAYER_HEIGHT = 1.3;
const CHUNK_SPAN = 16;
const HISTORY_LIMIT = 60;

const FOUNDATION_CELLS = {
  Foundation_1x1: [[0, 0]],
  Foundation_1x2: [[0, 0], [0, 1]],
  Foundation_1x3: [[0, 0], [0, 1], [0, 2]],
  Foundation_1x4: [[0, 0], [0, 1], [0, 2], [0, 3]],
  Foundation_2x2: [[0, 0], [1, 0], [0, 1], [1, 1]],
  Foundation_2x3: [[0, 0], [1, 0], [0, 1], [1, 1], [0, 2], [1, 2]],
  Foundation_2x4: [[0, 0], [1, 0], [0, 1], [1, 1], [0, 2], [1, 2], [0, 3], [1, 3]],
  Foundation_3x3: [
    [0, 0], [1, 0], [2, 0],
    [0, 1], [1, 1], [2, 1],
    [0, 2], [1, 2], [2, 2],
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
  default: [0.7, 0.45, 0.45],
};

const state = {
  mode: 'preview',
  index: null,
  renderer: null,
  dir: null,
  blueprint: null,
  steps: [],
  sourceName: '',
  kind: 'Island',
  entries: [],
  selected: null,
  history: [],
  future: [],
  filter: '',
  layers: new Set([0, 1, 2]),
  results: [],
};

const dom = {};
let sceneCache = [];

function boot() {
  for (const id of [
    'canvas', 'status', 'open', 'folder', 'export', 'tab-preview', 'tab-upgrade',
    'summaryBody', 'entries', 'search', 'inspector', 'layers',
    'dropzone', 'pick-files', 'pick-folder', 'file-input', 'folder-input',
    'results', 'resultsTitle', 'download-all', 'clear-results',
  ]) {
    dom[id] = document.getElementById(id);
  }
  dom.open.addEventListener('click', openWithPicker);
  dom.folder.addEventListener('click', pickBlueprintFolder);
  dom.export.addEventListener('click', exportCurrent);
  dom['tab-preview'].addEventListener('click', () => setMode('preview'));
  dom['tab-upgrade'].addEventListener('click', () => setMode('upgrade'));
  dom.search.addEventListener('input', () => {
    state.filter = dom.search.value.trim().toLowerCase();
    renderEntries();
  });
  for (const button of dom.layers.querySelectorAll('button[data-layer]')) {
    button.addEventListener('click', () => {
      const layer = Number(button.dataset.layer);
      if (state.layers.has(layer)) state.layers.delete(layer);
      else state.layers.add(layer);
      button.classList.toggle('active', state.layers.has(layer));
      rebuildScene();
    });
  }
  dom['pick-files'].addEventListener('click', () => dom['file-input'].click());
  dom['pick-folder'].addEventListener('click', () => dom['folder-input'].click());
  dom['file-input'].addEventListener('change', (event) => queueFiles(event.target.files));
  dom['folder-input'].addEventListener('change', (event) => queueFiles(event.target.files));
  dom['download-all'].addEventListener('click', downloadAll);
  dom['clear-results'].addEventListener('click', () => {
    state.results = [];
    renderResults();
  });
  for (const type of ['dragover', 'drop']) window.addEventListener(type, (event) => event.preventDefault());
  window.addEventListener('drop', (event) => {
    const files = [...(event.dataTransfer?.files || [])];
    if (!files.length) return;
    if (state.mode === 'upgrade' || files.length > 1) {
      setMode('upgrade');
      queueFiles(files);
    } else {
      openFile(files[0]);
    }
  });
  window.addEventListener('keydown', onKeyDown);
  window.addEventListener('resize', paint);
  new ResizeObserver(paint).observe(dom.canvas);
  restoreBlueprintFolder();
}

// ── 模式与状态 ───────────────────────────────────────────────

function setMode(mode) {
  state.mode = mode;
  document.body.dataset.mode = mode;
  dom['tab-preview'].classList.toggle('active', mode === 'preview');
  dom['tab-upgrade'].classList.toggle('active', mode === 'upgrade');
  if (mode === 'preview') paint();
}

function setStatus(text) {
  dom.status.textContent = text;
}

// ── 打开对话框的起始目录 ───────────────────────────────────────

const DIR_DB = 'shapez-toolkit-handles';

async function restoreBlueprintFolder() {
  state.dir = (await idbGet('blueprint-dir')) || null;
  if (state.dir) setStatus(`蓝图目录：${state.dir.name}（点「打开蓝图」就直接从这里开始）`);
}

async function pickBlueprintFolder() {
  if (!window.showDirectoryPicker) {
    setStatus('这个浏览器不支持选目录，直接用「打开蓝图」');
    return;
  }
  try {
    state.dir = await window.showDirectoryPicker({ id: 'blueprint', mode: 'read' });
    await idbSet('blueprint-dir', state.dir);
    setStatus(`蓝图目录已记住：${state.dir.name}`);
  } catch (error) {
    if (error.name !== 'AbortError') setStatus(`选目录失败：${error.message}`);
  }
}

async function openWithPicker() {
  if (!window.showOpenFilePicker) {
    dom['file-input'].click();
    return;
  }
  if (!state.dir && window.showDirectoryPicker) {
    try {
      state.dir = await window.showDirectoryPicker({ id: 'blueprint', mode: 'read' });
      await idbSet('blueprint-dir', state.dir);
    } catch (error) {
      if (error.name === 'AbortError') return;
    }
  }
  try {
    if (state.dir) {
      const permission = await state.dir.queryPermission({ mode: 'read' });
      if (permission !== 'granted' && (await state.dir.requestPermission({ mode: 'read' })) !== 'granted') {
        state.dir = null;
      }
    }
    const [handle] = await window.showOpenFilePicker({
      multiple: false,
      startIn: state.dir || undefined,
      types: [{ description: 'Shapez 2 蓝图', accept: { 'application/octet-stream': ['.spz2bp'] } }],
    });
    if (handle) await openFile(await handle.getFile());
  } catch (error) {
    if (error.name === 'AbortError') return;
    if (error.name === 'SecurityError' || error.name === 'TypeError') {
      dom['file-input'].click();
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
    // file:// 下 IndexedDB 可能被禁用，那就只在本次会话里记住目录。
  }
}

// ── 预览 ─────────────────────────────────────────────────────

async function ensureRenderer() {
  if (state.renderer) return;
  state.index = MODEL_INDEX;
  const blob = await gunzip(base64ToBytes(MODEL_BLOB_GZIP));
  state.renderer = new Renderer(dom.canvas, blob, state.index);
  installCameraControls();
  const error = state.renderer.gl.getError();
  if (error) setStatus(`WebGL 报错 ${error}，可能画不出来`);
}

function base64ToBytes(text) {
  const binary = atob(text);
  const bytes = new Uint8Array(binary.length);
  for (let index = 0; index < binary.length; index += 1) bytes[index] = binary.charCodeAt(index);
  return bytes;
}

async function openFile(file) {
  try {
    setStatus(`读取 ${file.name}…`);
    const text = await file.text();
    await showBlueprint(file.name, text);
    setMode('preview');
  } catch (error) {
    console.error(error);
    setStatus(`打不开 ${file.name}：${error.message}`);
  }
}

async function showBlueprint(name, text) {
  const decoded = await decodeBlueprint(text);
  const { blueprint, steps } = await upgradeBlueprint(decoded);
  state.blueprint = blueprint;
  state.steps = steps;
  state.sourceName = name;
  state.kind = blueprint.document.BP?.$type || 'Island';
  state.entries = entriesOf(state.blueprint.document.BP);
  state.selected = null;
  state.history = [];
  state.future = [];
  await ensureRenderer();
  renderSummary();
  renderEntries();
  renderInspector();
  rebuildScene();
  setStatus(`${name}：V ${decoded.document.V} → ${blueprint.document.V}，${state.entries.length} 条`);
}

function entriesOf(body) {
  return Array.isArray(body?.Entries) ? body.Entries.filter((item) => item && typeof item === 'object') : [];
}

function body() {
  return state.blueprint?.document?.BP || {};
}

function modelFor(id, layer) {
  const index = state.index;
  const pick = (entry) => (entry?.layers ? entry.layers[Math.min(layer, entry.layers.length - 1)] || entry.base : entry?.base);
  const direct = pick(index.buildings[id]);
  if (direct) return direct;
  for (const prefix of ['SpaceBelt_', 'SpacePipe_', 'Rail_']) {
    if (id.startsWith(prefix)) {
      const found = pick(index.buildings[`${id.slice(prefix.length)}InternalVariant`]);
      if (found) return found;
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
  const cells = FOUNDATION_CELLS[flipped ? id.slice(0, -8) : id];
  if (!cells) return null;
  return flipped ? cells.map(([x, y]) => [-x, y]) : cells;
}

function rotate2d(x, y, quarter) {
  let point = [x, y];
  for (let step = 0; step < (((quarter % 4) + 4) % 4); step += 1) point = [-point[1], point[0]];
  return point;
}

function layerOf(entry) {
  return state.kind === 'Building' ? number(entry.L) : number(entry.Z);
}

function buildScene() {
  const items = [];
  const visible = (layer) => state.layers.has(layer);
  const pushPlaceholder = (center, scale, radius, id) => {
    items.push({
      model: null,
      center,
      radius,
      tint: placeholderTint(String(id)),
      alpha: 1,
      matrix: composeMatrix(center, 0, scale),
      id,
    });
  };

  if (state.kind === 'Building') {
    state.entries.forEach((entry, index) => {
      if (!visible(number(entry.L))) return;
      const center = [number(entry.X), number(entry.L) * LAYER_HEIGHT, number(entry.Y)];
      items.push(instanceFor(modelFor(String(entry.T), number(entry.L)), center, number(entry.R), entry.T, index, 1.6));
    });
    return items;
  }

  state.entries.forEach((entry, index) => {
    const z = number(entry.Z);
    const baseY = z * LAYER_HEIGHT;
    const center = [number(entry.X) * CHUNK_SPAN + CHUNK_SPAN / 2, baseY, number(entry.Y) * CHUNK_SPAN + CHUNK_SPAN / 2];
    const cells = foundationCells(String(entry.T));
    if (cells) {
      if (visible(z)) {
        for (const [cx, cy] of cells) {
          const [dx, dy] = rotate2d(cx, cy, number(entry.R));
          pushPlaceholder(
            [center[0] + dx * CHUNK_SPAN, baseY, center[2] + dy * CHUNK_SPAN],
            [CHUNK_SPAN, 1, CHUNK_SPAN],
            CHUNK_SPAN * 0.7,
            entry.T,
          );
        }
      }
    } else if (visible(z)) {
      const model = modelFor(String(entry.T), z);
      items.push(instanceFor(model, center, number(entry.R), entry.T, index, CHUNK_SPAN * 0.6));
    }
    const nested = entry.B?.Entries;
    if (Array.isArray(nested) && visible(z)) {
      nested.forEach((building, buildingIndex) => {
        if (!building || typeof building !== 'object') return;
        if (!visible(z + number(building.L))) return;
        const rel = rotate2d(number(building.X) - CHUNK_SPAN / 2, number(building.Y) - CHUNK_SPAN / 2, number(entry.R));
        const position = [center[0] + rel[0], baseY + number(building.L) * LAYER_HEIGHT, center[2] + rel[1]];
        const item = instanceFor(
          modelFor(String(building.T), number(building.L)),
          position,
          number(building.R),
          building.T,
          index,
          1.5,
        );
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
    alpha: 1,
    matrix: composeMatrix(center, yaw, 1),
    id,
    entryIndex,
  };
}

function number(value) {
  return typeof value === 'number' ? value : 0;
}

function rebuildScene() {
  sceneCache = buildScene();
  renderSummary();
  paint();
}

function statsText() {
  const stats = state.renderer?.stats;
  if (!stats) return '—';
  const error = state.renderer.lastError;
  return `${stats.instances} 实例 · ${stats.width}×${stats.height}${error ? ` · 报错 ${error}` : ''}`;
}

function paint() {
  if (!state.renderer || state.mode !== 'preview') return;
  state.renderer.setInstances(sceneCache);
  state.renderer.render();
  const slot = document.getElementById('renderStats');
  if (slot) slot.textContent = statsText();
}

function renderSummary() {
  if (!state.blueprint) {
    dom.summaryBody.innerHTML = '<p class="hint">还没有打开蓝图</p>';
    return;
  }
  const version = state.blueprint.document.V;
  const steps = state.steps.filter((step) => step.status !== 'skipped');
  const problems = state.steps.filter((step) => step.status === 'unsupported');
  dom.summaryBody.innerHTML = `
    <div class="kv"><span>文件</span><code>${escapeHtml(state.sourceName)}</code></div>
    <div class="kv"><span>版本</span><code>V ${version} / 封装 ${state.blueprint.formatVersion}</code></div>
    <div class="kv"><span>条目</span><code>${state.entries.length}（${state.kind === 'Island' ? '岛' : '建筑'}）</code></div>
    <div class="kv"><span>需人工确认</span><code>${problems.length}</code></div>
    <div class="kv"><span>渲染</span><code id="renderStats">${statsText()}</code></div>
    <ul id="steps">${steps
      .map((step) => `<li class="${step.status}"><b>${escapeHtml(step.name)}</b> ${escapeHtml(step.detail || '')}</li>`)
      .join('')}</ul>`;
}

function renderEntries() {
  const filter = state.filter;
  const rows = [];
  state.entries.forEach((entry, index) => {
    if (filter && !String(entry.T).toLowerCase().includes(filter)) return;
    if (!state.layers.has(layerOf(entry))) return;
    rows.push(
      `<li class="${entry === state.selected ? 'selected' : ''}" data-index="${index}">` +
        `<span class="tag">${escapeHtml(String(entry.T))}</span>` +
        `<span class="coords">${number(entry.X)}, ${number(entry.Y)}, ${layerOf(entry)}</span></li>`,
    );
  });
  dom.entries.innerHTML = rows.length ? rows.join('') : '<li class="hint">没有条目</li>';
  for (const item of dom.entries.querySelectorAll('li[data-index]')) {
    item.addEventListener('click', () => selectEntry(state.entries[Number(item.dataset.index)]));
  }
}

function selectEntry(entry) {
  state.selected = entry || null;
  renderEntries();
  renderInspector();
  paint();
}

function renderInspector() {
  const entry = state.selected;
  if (!entry) {
    dom.inspector.innerHTML = '<p class="hint">点画布或列表里的条目</p>';
    return;
  }
  const layerKey = state.kind === 'Building' ? 'L' : 'Z';
  dom.inspector.innerHTML = `
    <div class="row"><span>类型</span><code>${escapeHtml(String(entry.T))}</code></div>
    <div class="row"><span>X</span><input type="number" id="field-x" value="${number(entry.X)}"></div>
    <div class="row"><span>Y</span><input type="number" id="field-y" value="${number(entry.Y)}"></div>
    <div class="row"><span>${layerKey === 'Z' ? '层 Z' : '层 L'}</span><input type="number" id="field-layer" value="${number(entry[layerKey])}"></div>
    <div class="row"><span>旋转 R</span><input type="number" id="field-r" value="${number(entry.R)}" min="0" max="3"></div>
    <div class="buttons">
      <button data-action="rot-">↺</button><button data-action="rot+">↻</button>
      <button data-action="layer-">层 −</button><button data-action="layer+">层 +</button>
      <button data-action="delete" class="danger">删除</button>
    </div>
    <p class="hint">方向键移动 · Q/E 旋转 · [ ] 换层 · Delete 删除</p>`;
  for (const [id, key] of [['field-x', 'X'], ['field-y', 'Y'], ['field-layer', layerKey], ['field-r', 'R']]) {
    const element = document.getElementById(id);
    element.addEventListener('change', () => {
      pushHistory();
      entry[key] = Number(element.value) || 0;
      rebuildScene();
      renderEntries();
    });
  }
  for (const button of dom.inspector.querySelectorAll('button[data-action]')) {
    button.addEventListener('click', () => {
      const action = button.dataset.action;
      pushHistory();
      if (action === 'delete') {
        state.entries.splice(state.entries.indexOf(entry), 1);
        syncEntries();
        state.selected = null;
      } else if (action === 'rot-') entry.R = (number(entry.R) + 3) % 4;
      else if (action === 'rot+') entry.R = (number(entry.R) + 1) % 4;
      else if (action === 'layer-') entry[layerKey] = Math.max(0, number(entry[layerKey]) - 1);
      else if (action === 'layer+') entry[layerKey] = number(entry[layerKey]) + 1;
      rebuildScene();
      renderEntries();
      renderInspector();
    });
  }
}

function syncEntries() {
  body().Entries = state.entries;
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
  state.entries = entriesOf(state.blueprint.document.BP);
  state.selected = null;
  rebuildScene();
  renderEntries();
  renderInspector();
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
    const hit = state.renderer.pick(event.clientX, event.clientY);
    selectEntry(hit && hit.entryIndex !== undefined ? state.entries[hit.entryIndex] : null);
  });
  canvas.addEventListener('wheel', (event) => {
    event.preventDefault();
    const camera = state.renderer.camera;
    camera.distance = Math.min(Math.max(camera.distance * (1 + event.deltaY * 0.0012), 3), 1500);
    paint();
  }, { passive: false });
}

function onKeyDown(event) {
  const modifier = event.ctrlKey || event.metaKey;
  if (modifier && (event.key === 'z' || event.key === 'Z')) {
    event.preventDefault();
    applyHistory(event.shiftKey ? 1 : -1);
    return;
  }
  if (modifier && (event.key === 'y' || event.key === 'Y')) {
    event.preventDefault();
    applyHistory(1);
    return;
  }
  if (state.mode !== 'preview' || !state.selected || event.target instanceof HTMLInputElement) return;
  const entry = state.selected;
  const layerKey = state.kind === 'Building' ? 'L' : 'Z';
  if (event.key === 'f' || event.key === 'F') {
    state.renderer.frame();
    paint();
    return;
  }
  if (event.key === 'Delete' || event.key === 'Backspace') {
    pushHistory();
    state.entries.splice(state.entries.indexOf(entry), 1);
    syncEntries();
    state.selected = null;
    rebuildScene();
    renderEntries();
    renderInspector();
    event.preventDefault();
    return;
  }
  const actions = {
    ArrowLeft: () => { entry.X = number(entry.X) - 1; },
    ArrowRight: () => { entry.X = number(entry.X) + 1; },
    ArrowUp: () => { entry.Y = number(entry.Y) - 1; },
    ArrowDown: () => { entry.Y = number(entry.Y) + 1; },
    q: () => { entry.R = (number(entry.R) + 3) % 4; },
    e: () => { entry.R = (number(entry.R) + 1) % 4; },
    '[': () => { entry[layerKey] = Math.max(0, number(entry[layerKey]) - 1); },
    ']': () => { entry[layerKey] = number(entry[layerKey]) + 1; },
  };
  const action = actions[event.key] || actions[String(event.key).toLowerCase()];
  if (!action) return;
  event.preventDefault();
  pushHistory();
  action();
  rebuildScene();
  renderEntries();
  renderInspector();
}

async function exportCurrent() {
  if (!state.blueprint) {
    setStatus('先打开一份蓝图');
    return;
  }
  const text = await encodeBlueprint(state.blueprint);
  download(`${baseName(state.sourceName)}-V${state.blueprint.document.V}.spz2bp`, text);
  setStatus(`已导出 ${baseName(state.sourceName)}-V${state.blueprint.document.V}.spz2bp`);
}

// ── 升级（单份与批量）────────────────────────────────────────

async function queueFiles(fileList) {
  const files = [...(fileList || [])].filter((file) => /\.(spz2bp|txt)$/i.test(file.name));
  if (!files.length) {
    setStatus('没有找到 .spz2bp 文件');
    return;
  }
  setMode('upgrade');
  for (const file of files) {
    const row = { name: file.name, state: 'working', source: '', target: '', detail: '', text: '' };
    state.results.push(row);
    renderResults();
    try {
      const decoded = await decodeBlueprint(await file.text());
      const { blueprint, steps } = await upgradeBlueprint(decoded);
      row.source = `V ${decoded.document.V} / 封装 ${decoded.formatVersion}`;
      row.target = `V ${blueprint.document.V} / 封装 ${blueprint.formatVersion}`;
      row.text = await encodeBlueprint(blueprint);
      const applied = steps.filter((step) => step.status === 'applied').map((step) => step.name);
      const problems = steps.filter((step) => step.status === 'unsupported');
      row.state = 'ok';
      row.detail = applied.length ? `改了：${applied.join('、')}` : '不需要改动';
      row.problems = problems;
      row.outName = `${baseName(file.name)}-V${blueprint.document.V}.spz2bp`;
    } catch (error) {
      row.state = 'failed';
      row.detail = error.message;
    }
    renderResults();
  }
  setStatus(`升级完成 ${state.results.filter((row) => row.state === 'ok').length} 份`);
}

function renderResults() {
  const rows = state.results;
  dom.results.innerHTML = rows
    .map(
      (row, index) => `
      <tr class="${row.state === 'failed' ? 'failed' : ''}">
        <td class="name" title="${escapeHtml(row.name)}">${escapeHtml(row.name)}</td>
        <td>${escapeHtml(row.source || '—')}</td>
        <td>${row.state === 'failed' ? '<span class="bad">失败</span>' : escapeHtml(row.target || '…')}</td>
        <td class="detail">${escapeHtml(row.detail || '')}${(row.problems || [])
          .map((step) => `<div class="bad">${escapeHtml(step.name)}：${escapeHtml(step.detail || '')}</div>`)
          .join('')}</td>
        <td><button data-download="${index}" ${row.state === 'ok' ? '' : 'disabled'}>下载</button></td>
      </tr>`,
    )
    .join('');
  dom.resultsTitle.textContent = rows.length
    ? `${rows.filter((row) => row.state === 'ok').length} / ${rows.length} 份升级成功`
    : '还没有升级任何文件';
  dom['download-all'].disabled = !rows.some((row) => row.state === 'ok');
  dom['clear-results'].disabled = !rows.length;
  for (const button of dom.results.querySelectorAll('button[data-download]')) {
    button.addEventListener('click', () => {
      const row = rows[Number(button.dataset.download)];
      if (row.state === 'ok') download(row.outName, row.text);
    });
  }
}

async function downloadAll() {
  const ready = state.results.filter((row) => row.state === 'ok');
  if (!ready.length) return;
  const used = new Set();
  const entries = ready.map((row) => {
    let name = row.outName;
    for (let index = 2; used.has(name.toLowerCase()); index += 1) {
      name = row.outName.replace(/\.spz2bp$/i, ` (${index}).spz2bp`);
    }
    used.add(name.toLowerCase());
    return { name, text: row.text };
  });
  if (entries.length === 1) {
    download(entries[0].name, entries[0].text);
    return;
  }
  const zip = buildZip(entries);
  download(`shapez2-upgraded-${new Date().toISOString().slice(0, 10)}.zip`, zip);
  setStatus(`已打包 ${entries.length} 份`);
}

// 只做 store（不压缩）的 ZIP：升级结果本身已经是 gzip 文本，再压没有收益。
const CRC_TABLE = (() => {
  const table = new Uint32Array(256);
  for (let index = 0; index < 256; index += 1) {
    let value = index;
    for (let bit = 0; bit < 8; bit += 1) value = value & 1 ? 0xedb88320 ^ (value >>> 1) : value >>> 1;
    table[index] = value >>> 0;
  }
  return table;
})();

function crc32(bytes) {
  let crc = 0xffffffff;
  for (const byte of bytes) crc = CRC_TABLE[(crc ^ byte) & 0xff] ^ (crc >>> 8);
  return (crc ^ 0xffffffff) >>> 0;
}

function buildZip(entries) {
  const encoder = new TextEncoder();
  const chunks = [];
  const central = [];
  let offset = 0;
  for (const entry of entries) {
    const nameBytes = encoder.encode(entry.name);
    const data = encoder.encode(entry.text);
    const crc = crc32(data);
    const local = new Uint8Array(30 + nameBytes.length);
    const view = new DataView(local.buffer);
    view.setUint32(0, 0x04034b50, true);
    view.setUint16(4, 20, true);
    view.setUint16(6, 0x0800, true);
    view.setUint16(8, 0, true);
    view.setUint32(10, 0, true);
    view.setUint32(14, crc, true);
    view.setUint32(18, data.length, true);
    view.setUint32(22, data.length, true);
    view.setUint16(26, nameBytes.length, true);
    local.set(nameBytes, 30);
    chunks.push(local, data);
    const record = new Uint8Array(46 + nameBytes.length);
    const recordView = new DataView(record.buffer);
    recordView.setUint32(0, 0x02014b50, true);
    recordView.setUint16(4, 20, true);
    recordView.setUint16(6, 20, true);
    recordView.setUint16(8, 0x0800, true);
    recordView.setUint32(12, 0, true);
    recordView.setUint32(16, crc, true);
    recordView.setUint32(20, data.length, true);
    recordView.setUint32(24, data.length, true);
    recordView.setUint16(28, nameBytes.length, true);
    recordView.setUint32(42, offset, true);
    record.set(nameBytes, 46);
    central.push(record);
    offset += local.length + data.length;
  }
  const centralSize = central.reduce((sum, chunk) => sum + chunk.length, 0);
  const end = new Uint8Array(22);
  const endView = new DataView(end.buffer);
  endView.setUint32(0, 0x06054b50, true);
  endView.setUint16(8, entries.length, true);
  endView.setUint16(10, entries.length, true);
  endView.setUint32(12, centralSize, true);
  endView.setUint32(16, offset, true);
  return new Blob([...chunks, ...central, end], { type: 'application/zip' });
}

function download(name, content) {
  const blob = content instanceof Blob ? content : new Blob([content], { type: 'text/plain' });
  const link = document.createElement('a');
  link.href = URL.createObjectURL(blob);
  link.download = name;
  link.click();
  setTimeout(() => URL.revokeObjectURL(link.href), 4000);
}

function baseName(name) {
  return String(name || 'blueprint').replace(/\.(spz2bp|txt)$/i, '');
}

function escapeHtml(text) {
  return String(text).replace(/[&<>"]/g, (char) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;' })[char]);
}

boot();
