// WebGL2 渲染：一次上传烘焙好的模型，按模型分组实例化绘制；提供轨道相机与拾取。

const VERTEX_BYTES = 20;
const INSTANCE_FLOATS = 16;

function mat4Identity() {
  return new Float32Array([1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]);
}

function mat4Multiply(a, b) {
  const out = new Float32Array(16);
  for (let row = 0; row < 4; row += 1) {
    for (let col = 0; col < 4; col += 1) {
      let sum = 0;
      for (let k = 0; k < 4; k += 1) sum += a[k * 4 + row] * b[col * 4 + k];
      out[col * 4 + row] = sum;
    }
  }
  return out;
}

function mat4Perspective(fov, aspect, near, far) {
  const f = 1 / Math.tan(fov / 2);
  const out = new Float32Array(16);
  out[0] = f / aspect;
  out[5] = f;
  out[10] = (far + near) / (near - far);
  out[11] = -1;
  out[14] = (2 * far * near) / (near - far);
  return out;
}

function mat4LookAt(eye, target, up) {
  const z = normalize([eye[0] - target[0], eye[1] - target[1], eye[2] - target[2]]);
  const x = normalize(cross(up, z));
  const y = cross(z, x);
  return new Float32Array([
    x[0], y[0], z[0], 0,
    x[1], y[1], z[1], 0,
    x[2], y[2], z[2], 0,
    -dot(x, eye), -dot(y, eye), -dot(z, eye), 1,
  ]);
}

function mat4Invert(m) {
  const out = new Float32Array(16);
  const [a00, a01, a02, a03, a10, a11, a12, a13, a20, a21, a22, a23, a30, a31, a32, a33] = m;
  const b00 = a00 * a11 - a01 * a10;
  const b01 = a00 * a12 - a02 * a10;
  const b02 = a00 * a13 - a03 * a10;
  const b03 = a01 * a12 - a02 * a11;
  const b04 = a01 * a13 - a03 * a11;
  const b05 = a02 * a13 - a03 * a12;
  const b06 = a20 * a31 - a21 * a30;
  const b07 = a20 * a32 - a22 * a30;
  const b08 = a20 * a33 - a23 * a30;
  const b09 = a21 * a32 - a22 * a31;
  const b10 = a21 * a33 - a23 * a31;
  const b11 = a22 * a33 - a23 * a32;
  const det = b00 * b11 - b01 * b10 + b02 * b09 + b03 * b08 - b04 * b07 + b05 * b06;
  if (!det) return mat4Identity();
  const d = 1 / det;
  out[0] = (a11 * b11 - a12 * b10 + a13 * b09) * d;
  out[1] = (a02 * b10 - a01 * b11 - a03 * b09) * d;
  out[2] = (a31 * b05 - a32 * b04 + a33 * b03) * d;
  out[3] = (a22 * b04 - a21 * b05 - a23 * b03) * d;
  out[4] = (a12 * b08 - a10 * b11 - a13 * b07) * d;
  out[5] = (a00 * b11 - a02 * b08 + a03 * b07) * d;
  out[6] = (a32 * b02 - a30 * b05 - a33 * b01) * d;
  out[7] = (a20 * b05 - a22 * b02 + a23 * b01) * d;
  out[8] = (a10 * b10 - a11 * b08 + a13 * b06) * d;
  out[9] = (a01 * b08 - a00 * b10 - a03 * b06) * d;
  out[10] = (a30 * b04 - a31 * b02 + a33 * b00) * d;
  out[11] = (a21 * b02 - a20 * b04 - a23 * b00) * d;
  out[12] = (a11 * b07 - a10 * b09 - a12 * b06) * d;
  out[13] = (a00 * b09 - a01 * b07 + a02 * b06) * d;
  out[14] = (a31 * b01 - a30 * b03 - a32 * b00) * d;
  out[15] = (a20 * b03 - a21 * b01 + a22 * b00) * d;
  return out;
}

function composeMatrix(position, yaw, scale = [1, 1, 1]) {
  const [sx, sy, sz] = Array.isArray(scale) ? scale : [scale, scale, scale];
  const cos = Math.cos(yaw);
  const sin = Math.sin(yaw);
  return new Float32Array([
    cos * sx, 0, -sin * sx, 0,
    0, sy, 0, 0,
    sin * sz, 0, cos * sz, 0,
    position[0], position[1], position[2], 1,
  ]);
}

function normalize(v) {
  const length = Math.hypot(v[0], v[1], v[2]) || 1;
  return [v[0] / length, v[1] / length, v[2] / length];
}

function cross(a, b) {
  return [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
}

function dot(a, b) {
  return a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
}

const MESH_VERTEX = `#version 300 es
layout(location = 0) in vec3 aPosition;
layout(location = 1) in vec4 aNormal;
layout(location = 2) in vec4 aColor;
layout(location = 3) in vec4 aM0;
layout(location = 4) in vec4 aM1;
layout(location = 5) in vec4 aM2;
layout(location = 6) in vec4 aM3;
uniform mat4 uViewProj;
out vec3 vNormal;
out vec3 vColor;
void main() {
  mat4 model = mat4(aM0, aM1, aM2, aM3);
  vNormal = mat3(model) * aNormal.xyz;
  vColor = aColor.rgb;
  gl_Position = uViewProj * model * vec4(aPosition, 1.0);
}`;

const MESH_FRAGMENT = `#version 300 es
precision mediump float;
in vec3 vNormal;
in vec3 vColor;
uniform vec3 uTint;
uniform float uAlpha;
out vec4 outColor;
void main() {
  vec3 n = normalize(vNormal);
  float sun = max(dot(n, normalize(vec3(0.45, 1.0, 0.55))), 0.0);
  float fill = max(dot(n, normalize(vec3(-0.7, 0.35, -0.5))), 0.0);
  float light = 0.42 + 0.46 * sun + 0.12 * fill;
  vec3 base = mix(vColor * 0.82, vColor, sun);
  outColor = vec4(base * uTint * light, uAlpha);
}`;

const LINE_VERTEX = `#version 300 es
layout(location = 0) in vec3 aPosition;
uniform mat4 uViewProj;
void main() {
  gl_Position = uViewProj * vec4(aPosition, 1.0);
}`;

const LINE_FRAGMENT = `#version 300 es
precision mediump float;
uniform vec4 uColor;
out vec4 outColor;
void main() {
  outColor = uColor;
}`;

function compile(gl, type, source) {
  const shader = gl.createShader(type);
  gl.shaderSource(shader, source);
  gl.compileShader(shader);
  if (!gl.getShaderParameter(shader, gl.COMPILE_STATUS)) {
    throw new Error(`着色器编译失败：${gl.getShaderInfoLog(shader)}`);
  }
  return shader;
}

function createProgram(gl, vertexSource, fragmentSource) {
  const program = gl.createProgram();
  gl.attachShader(program, compile(gl, gl.VERTEX_SHADER, vertexSource));
  gl.attachShader(program, compile(gl, gl.FRAGMENT_SHADER, fragmentSource));
  gl.linkProgram(program);
  if (!gl.getProgramParameter(program, gl.LINK_STATUS)) {
    throw new Error(`着色器链接失败：${gl.getProgramInfoLog(program)}`);
  }
  return program;
}

class Renderer {
  constructor(canvas, modelBlob, modelIndex) {
    this.canvas = canvas;
    this.gl = canvas.getContext('webgl2', { antialias: true });
    if (!this.gl) throw new Error('这个浏览器不支持 WebGL2');
    this.index = modelIndex;
    this.instances = [];
    this.batches = new Map();
    this.camera = { yaw: -0.9, pitch: 0.72, distance: 90, target: [0, 0, 0] };
    this.tint = [1, 1, 1];
    this.selected = null;
    this.#uploadModels(modelBlob);
    this.#setupPrograms();
  }

  #uploadModels(blob) {
    const gl = this.gl;
    this.vertexBuffer = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, this.vertexBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, blob, gl.STATIC_DRAW);
    // 顶点与索引在同一块数据里，索引那一份必须挂在 ELEMENT_ARRAY_BUFFER 上，
    // 否则 drawElements 会直接报 INVALID_OPERATION。
    this.indexBuffer = gl.createBuffer();
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, this.indexBuffer);
    gl.bufferData(gl.ELEMENT_ARRAY_BUFFER, blob, gl.STATIC_DRAW);
    this.vertexArray = gl.createVertexArray();
    gl.bindVertexArray(this.vertexArray);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.vertexBuffer);
    gl.bindBuffer(gl.ELEMENT_ARRAY_BUFFER, this.indexBuffer);
    const stride = VERTEX_BYTES;
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, stride, 0);
    gl.enableVertexAttribArray(1);
    gl.vertexAttribPointer(1, 4, gl.BYTE, true, stride, 12);
    gl.enableVertexAttribArray(2);
    gl.vertexAttribPointer(2, 4, gl.UNSIGNED_BYTE, true, stride, 16);
    this.instanceBuffer = gl.createBuffer();
    gl.bindBuffer(gl.ARRAY_BUFFER, this.instanceBuffer);
    for (let slot = 0; slot < 4; slot += 1) {
      const location = 3 + slot;
      gl.enableVertexAttribArray(location);
      gl.vertexAttribPointer(location, 4, gl.FLOAT, false, INSTANCE_FLOATS * 4, slot * 16);
      gl.vertexAttribDivisor(location, 1);
    }
    gl.bindVertexArray(null);
  }

  #setupPrograms() {
    const gl = this.gl;
    this.meshProgram = createProgram(gl, MESH_VERTEX, MESH_FRAGMENT);
    this.meshUniforms = {
      viewProj: gl.getUniformLocation(this.meshProgram, 'uViewProj'),
      tint: gl.getUniformLocation(this.meshProgram, 'uTint'),
      alpha: gl.getUniformLocation(this.meshProgram, 'uAlpha'),
    };
    this.lineProgram = createProgram(gl, LINE_VERTEX, LINE_FRAGMENT);
    this.lineUniforms = {
      viewProj: gl.getUniformLocation(this.lineProgram, 'uViewProj'),
      color: gl.getUniformLocation(this.lineProgram, 'uColor'),
    };
    this.gridBuffer = gl.createBuffer();
    this.gridArray = gl.createVertexArray();
    gl.bindVertexArray(this.gridArray);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.gridBuffer);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 3, gl.FLOAT, false, 0, 0);
    gl.bindVertexArray(null);
  }

  setInstances(instances) {
    this.instances = instances;
    this.batches = new Map();
    for (const item of instances) {
      const key = item.model || `#${item.tint.join(',')}`;
      if (!this.batches.has(key)) this.batches.set(key, []);
      this.batches.get(key).push(item);
    }
    this.#updateBounds();
    if (!this.fitted) {
      this.fitted = true;
      this.frame();
    }
  }

  #updateBounds() {
    const min = [Infinity, Infinity, Infinity];
    const max = [-Infinity, -Infinity, -Infinity];
    for (const item of this.instances) {
      for (let axis = 0; axis < 3; axis += 1) {
        min[axis] = Math.min(min[axis], item.center[axis]);
        max[axis] = Math.max(max[axis], item.center[axis]);
      }
    }
    if (!Number.isFinite(min[0])) {
      min.splice(0, 3, -20, -2, -20);
      max.splice(0, 3, 20, 6, 20);
    }
    this.bounds = { min, max };
  }

  // 只在第一次装载或用户主动要求时把镜头对准内容，编辑过程中保持当前视角。
  frame() {
    const { min, max } = this.bounds;
    this.camera.target = [(min[0] + max[0]) / 2, (min[1] + max[1]) / 2, (min[2] + max[2]) / 2];
    const size = Math.max(max[0] - min[0], max[2] - min[2], 12);
    this.camera.distance = Math.min(Math.max(size * 0.95, 20), 900);
  }

  #viewProjection() {
    const { yaw, pitch, distance, target } = this.camera;
    const eye = [
      target[0] + distance * Math.cos(pitch) * Math.sin(yaw),
      target[1] + distance * Math.sin(pitch),
      target[2] + distance * Math.cos(pitch) * Math.cos(yaw),
    ];
    const view = mat4LookAt(eye, target, [0, 1, 0]);
    const aspect = this.canvas.width / Math.max(this.canvas.height, 1);
    const projection = mat4Perspective(Math.PI / 4, aspect, 0.5, 4000);
    return { matrix: mat4Multiply(projection, view), eye };
  }

  #buildGrid() {
    const gl = this.gl;
    const { min, max } = this.bounds;
    const step = 16;
    const fromX = Math.floor(min[0] / step) * step - step;
    const toX = Math.ceil(max[0] / step) * step + step;
    const fromZ = Math.floor(min[2] / step) * step - step;
    const toZ = Math.ceil(max[2] / step) * step + step;
    const points = [];
    const y = -0.02;
    for (let x = fromX; x <= toX; x += step) points.push(x, y, fromZ, x, y, toZ);
    for (let z = fromZ; z <= toZ; z += step) points.push(fromX, y, z, toX, y, z);
    gl.bindBuffer(gl.ARRAY_BUFFER, this.gridBuffer);
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array(points), gl.DYNAMIC_DRAW);
    this.gridCount = points.length / 3;
  }

  render() {
    const gl = this.gl;
    const ratio = Math.min(window.devicePixelRatio || 1, 2);
    const width = Math.max(1, Math.round(this.canvas.clientWidth * ratio));
    const height = Math.max(1, Math.round(this.canvas.clientHeight * ratio));
    if (this.canvas.width !== width || this.canvas.height !== height) {
      this.canvas.width = width;
      this.canvas.height = height;
    }
    gl.viewport(0, 0, width, height);
    gl.clearColor(0.07, 0.08, 0.1, 1);
    gl.enable(gl.DEPTH_TEST);
    gl.disable(gl.CULL_FACE);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);

    const { matrix } = this.#viewProjection();
    this.#buildGrid();

    gl.useProgram(this.lineProgram);
    gl.uniformMatrix4fv(this.lineUniforms.viewProj, false, matrix);
    gl.uniform4f(this.lineUniforms.color, 0.25, 0.28, 0.33, 1);
    gl.bindVertexArray(this.gridArray);
    gl.drawArrays(gl.LINES, 0, this.gridCount);

    gl.useProgram(this.meshProgram);
    gl.uniformMatrix4fv(this.meshUniforms.viewProj, false, matrix);
    gl.bindVertexArray(this.vertexArray);

    for (const [, items] of this.batches) {
      const first = items[0];
      if (first.model) {
        const model = this.index.models[first.model];
        if (!model) continue;
        const data = new Float32Array(items.length * INSTANCE_FLOATS);
        items.forEach((item, index) => data.set(item.matrix, index * INSTANCE_FLOATS));
        gl.bindBuffer(gl.ARRAY_BUFFER, this.instanceBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
        gl.uniform3f(this.meshUniforms.tint, 1, 1, 1);
        gl.uniform1f(this.meshUniforms.alpha, 1);
        gl.drawElementsInstanced(
          gl.TRIANGLES,
          model.indexCount,
          gl.UNSIGNED_INT,
          model.indexOffset * 4,
          items.length,
        );
      } else {
        const data = new Float32Array(items.length * INSTANCE_FLOATS);
        items.forEach((item, index) => data.set(item.matrix, index * INSTANCE_FLOATS));
        gl.bindBuffer(gl.ARRAY_BUFFER, this.instanceBuffer);
        gl.bufferData(gl.ARRAY_BUFFER, data, gl.DYNAMIC_DRAW);
        gl.uniform3f(this.meshUniforms.tint, first.tint[0], first.tint[1], first.tint[2]);
        gl.uniform1f(this.meshUniforms.alpha, first.alpha ?? 1);
        const box = this.index.models.__box;
        gl.drawElementsInstanced(gl.TRIANGLES, box.indexCount, gl.UNSIGNED_INT, box.indexOffset * 4, items.length);
      }
    }
    gl.bindVertexArray(null);
    this.stats = {
      instances: this.instances.length,
      batches: this.batches.size,
      width,
      height,
    };
    this.lastError = gl.getError();
  }

  // 屏幕点投到某个水平面上，供放置与拖动定位。
  groundPoint(clientX, clientY, planeY = 0) {
    const { eye, direction } = this.#ray(clientX, clientY);
    if (Math.abs(direction[1]) < 1e-6) return null;
    const distance = (planeY - eye[1]) / direction[1];
    if (distance <= 0) return null;
    return [eye[0] + direction[0] * distance, planeY, eye[2] + direction[2] * distance];
  }

  #ray(clientX, clientY) {
    const rect = this.canvas.getBoundingClientRect();
    const ndcX = ((clientX - rect.left) / rect.width) * 2 - 1;
    const ndcY = 1 - ((clientY - rect.top) / rect.height) * 2;
    const { matrix, eye } = this.#viewProjection();
    const inverse = mat4Invert(matrix);
    const unproject = (z) => {
      const x = inverse[0] * ndcX + inverse[4] * ndcY + inverse[8] * z + inverse[12];
      const y = inverse[1] * ndcX + inverse[5] * ndcY + inverse[9] * z + inverse[13];
      const t = inverse[2] * ndcX + inverse[6] * ndcY + inverse[10] * z + inverse[14];
      const w = inverse[3] * ndcX + inverse[7] * ndcY + inverse[11] * z + inverse[15];
      return [x / w, y / w, t / w];
    };
    const near = unproject(-1);
    const far = unproject(1);
    return { eye, direction: normalize([far[0] - near[0], far[1] - near[1], far[2] - near[2]]) };
  }

  pick(clientX, clientY) {
    const rect = this.canvas.getBoundingClientRect();
    const ndcX = ((clientX - rect.left) / rect.width) * 2 - 1;
    const ndcY = 1 - ((clientY - rect.top) / rect.height) * 2;
    const { matrix, eye } = this.#viewProjection();
    const inverse = mat4Invert(matrix);
    const unproject = (z) => {
      const x = inverse[0] * ndcX + inverse[4] * ndcY + inverse[8] * z + inverse[12];
      const y = inverse[1] * ndcX + inverse[5] * ndcY + inverse[9] * z + inverse[13];
      const t = inverse[2] * ndcX + inverse[6] * ndcY + inverse[10] * z + inverse[14];
      const w = inverse[3] * ndcX + inverse[7] * ndcY + inverse[11] * z + inverse[15];
      return [x / w, y / w, t / w];
    };
    const near = unproject(-1);
    const far = unproject(1);
    const direction = normalize([far[0] - near[0], far[1] - near[1], far[2] - near[2]]);
    let best = null;
    for (const item of this.instances) {
      const distance = raySphere(eye, direction, item.center, item.radius);
      if (distance === null) continue;
      if (!best || distance < best.distance) best = { item, distance };
    }
    return best ? best.item : null;
  }
}

function raySphere(origin, direction, center, radius) {
  const ox = origin[0] - center[0];
  const oy = origin[1] - center[1];
  const oz = origin[2] - center[2];
  const b = ox * direction[0] + oy * direction[1] + oz * direction[2];
  const c = ox * ox + oy * oy + oz * oz - radius * radius;
  const disc = b * b - c;
  if (disc < 0) return null;
  const root = Math.sqrt(disc);
  const near = -b - root;
  return near > 0 ? near : null;
}
