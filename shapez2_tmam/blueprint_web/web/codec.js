// .spz2bp 编解码：`SHAPEZ2-<封装>-<base64(gzip(json))><追加数据>_<长度>$`

const MAGIC_PREFIX = 'SHAPEZ2-';
const MAGIC_SUFFIX = '$';
const FORMAT_MIN = 1;
const FORMAT_MAX = 5;

class BlueprintError extends Error {}

async function gunzip(bytes) {
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'));
  return new Uint8Array(await new Response(stream).arrayBuffer());
}

async function gzip(bytes) {
  const stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream('gzip'));
  return new Uint8Array(await new Response(stream).arrayBuffer());
}

function toBase64(bytes) {
  let text = '';
  const CHUNK = 0x8000;
  for (let index = 0; index < bytes.length; index += CHUNK) {
    text += String.fromCharCode.apply(null, bytes.subarray(index, index + CHUNK));
  }
  return btoa(text);
}

function fromBase64(text) {
  const binary = atob(text);
  const bytes = new Uint8Array(binary.length);
  for (let index = 0; index < binary.length; index += 1) bytes[index] = binary.charCodeAt(index);
  return bytes;
}

// 结尾的 `_<长度>` 之后才是追加数据，封装 1..4 没有这一段。
function splitAppended(tail) {
  const marker = tail.lastIndexOf('_');
  if (marker < 0) return [tail, ''];
  const lengthText = tail.slice(marker + 1);
  if (!/^\d+$/.test(lengthText)) return [tail, ''];
  const length = Number(lengthText);
  const start = marker - length;
  if (start < 0) throw new BlueprintError('声明的追加数据长度超过剩余长度');
  const customData = tail.slice(start, marker);
  const payload = tail.slice(0, start);
  if (!payload) throw new BlueprintError('缺少 base64 内容');
  let items;
  try {
    items = JSON.parse(customData);
  } catch (error) {
    throw new BlueprintError(`追加数据不是 JSON：${error.message}`);
  }
  if (!Array.isArray(items)) throw new BlueprintError('追加数据不是 JSON 数组');
  return [payload, customData];
}

async function decodeBlueprint(text) {
  const stripped = String(text).trim();
  if (!stripped.startsWith(MAGIC_PREFIX)) throw new BlueprintError(`缺少前缀 ${MAGIC_PREFIX}`);
  if (!stripped.endsWith(MAGIC_SUFFIX)) throw new BlueprintError(`缺少结尾 ${MAGIC_SUFFIX}`);
  const inner = stripped.slice(MAGIC_PREFIX.length, -MAGIC_SUFFIX.length);
  const dash = inner.indexOf('-');
  if (dash < 0) throw new BlueprintError('格式号缺失');
  const formatVersion = Number(inner.slice(0, dash));
  if (!Number.isInteger(formatVersion) || formatVersion < FORMAT_MIN || formatVersion > FORMAT_MAX) {
    throw new BlueprintError(`格式号不在 ${FORMAT_MIN}..${FORMAT_MAX} 之间`);
  }
  const [payload, customData] = splitAppended(inner.slice(dash + 1));
  let document;
  try {
    document = JSON.parse(new TextDecoder().decode(await gunzip(fromBase64(payload))));
  } catch (error) {
    throw new BlueprintError(`内容解压失败：${error.message}`);
  }
  return { document, formatVersion, customData };
}

async function encodeBlueprint(blueprint) {
  const text = JSON.stringify(blueprint.document);
  const payload = toBase64(await gzip(new TextEncoder().encode(text)));
  const appended = blueprint.customData ? `${blueprint.customData}_${blueprint.customData.length}` : '';
  return `${MAGIC_PREFIX}${blueprint.formatVersion}-${payload}${appended}${MAGIC_SUFFIX}`;
}

function readCustomData(blueprint) {
  if (!blueprint.customData) return [];
  try {
    const items = JSON.parse(blueprint.customData);
    return Array.isArray(items) ? items : [];
  } catch {
    return [];
  }
}

function buildCustomData(items) {
  return items.length ? JSON.stringify(items) : '';
}

if (typeof module !== 'undefined') {
  module.exports = {
    BlueprintError,
    decodeBlueprint,
    encodeBlueprint,
    readCustomData,
    buildCustomData,
  };
}
