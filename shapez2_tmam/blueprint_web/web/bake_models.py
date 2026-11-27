"""把 vortex 的 glTF 建筑模型烘成网页能直接吃的紧凑二进制。

每个模型只保留位置、法线与顶点色：位置 float32×3，法线 int8×4，颜色 uint8×4，
共 20 字节一个顶点，索引统一 uint32。烘完按 4 字节对齐拼成一整块，配一份索引 JSON，
网页侧只解码一次就能全画出来。

    .venv/Scripts/python.exe -m shapez2_tmam.blueprint_web.web.bake_models --source <vortex> --out <目录>
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import struct
import sys
from typing import Any

MODEL_GLOB = "apps/sveltekit/static/models/buildings/*.gltf"
MAPPING_FILE = "apps/sveltekit/src/lib/components/blueprint/blueprint-building.ts"
VERTEX_BYTES = 20
COMPONENT = {5120: ("b", 1), 5121: ("B", 1), 5122: ("h", 2), 5123: ("H", 2), 5125: ("I", 4), 5126: ("f", 4)}
TYPE_SIZE = {"SCALAR": 1, "VEC2": 2, "VEC3": 3, "VEC4": 4}
ENTRY_RE = re.compile(r"^\s{2}([A-Za-z0-9_]+): \{\s*$", re.MULTILINE)
BASE_RE = re.compile(r"base: ([A-Za-z0-9_]+),")
LAYERS_RE = re.compile(r"layers: \[([^\]]*)\],")


def parse_mapping(path: pathlib.Path) -> dict[str, dict[str, Any]]:
    """从 vortex 的映射表里取出 建筑 id → 各层用的模型名。"""
    text = path.read_text(encoding="utf-8")
    start = text.index("const BUILDINGS")
    block = text[start:]
    result: dict[str, dict[str, Any]] = {}
    entries = list(ENTRY_RE.finditer(block))
    for index, match in enumerate(entries):
        end = entries[index + 1].start() if index + 1 < len(entries) else len(block)
        body = block[match.end() : end]
        base = BASE_RE.search(body)
        if base is None:
            continue
        layers = LAYERS_RE.search(body)
        result[match.group(1)] = {
            "base": base.group(1),
            "layers": [name.strip() for name in layers.group(1).split(",") if name.strip()] if layers else None,
        }
    return result


def read_accessor(document: dict[str, Any], binary: bytes, index: int) -> list[tuple[float, ...]]:
    """按 accessor 定义读出数组，只支持 glTF 里常见的扁平布局。"""
    accessor = document["accessors"][index]
    view = document["bufferViews"][accessor["bufferView"]]
    fmt, size = COMPONENT[accessor["componentType"]]
    width = TYPE_SIZE[accessor["type"]]
    stride = view.get("byteStride") or size * width
    offset = view.get("byteOffset", 0) + accessor.get("byteOffset", 0)
    data = binary[offset : offset + stride * accessor["count"]]
    values = struct.unpack_from(f"<{accessor['count'] * width}{fmt}", data) if accessor["count"] else ()
    return [tuple(values[item * width : (item + 1) * width]) for item in range(accessor["count"])]


def load_model(path: pathlib.Path) -> dict[str, Any]:
    """读一个 glTF（外链 .bin），返回顶点、法线、颜色与索引。"""
    document = json.loads(path.read_text(encoding="utf-8"))
    binary = (path.parent / document["buffers"][0]["uri"]).read_bytes()
    positions: list[tuple[float, ...]] = []
    normals: list[tuple[float, ...]] = []
    colors: list[tuple[float, ...]] = []
    indices: list[int] = []
    for mesh in document.get("meshes", []):
        for primitive in mesh["primitives"]:
            attributes = primitive["attributes"]
            base = len(positions)
            positions.extend(read_accessor(document, binary, attributes["POSITION"]))
            if "NORMAL" in attributes:
                normals.extend(read_accessor(document, binary, attributes["NORMAL"]))
            else:
                normals.extend([(0.0, 1.0, 0.0)] * len(positions[base:]))
            if "COLOR_0" in attributes:
                colors.extend(read_accessor(document, binary, attributes["COLOR_0"]))
            else:
                colors.extend([(1.0, 1.0, 1.0, 1.0)] * len(positions[base:]))
            if "indices" in primitive:
                indices.extend(int(value[0]) + base for value in read_accessor(document, binary, primitive["indices"]))
            else:
                indices.extend(range(base, len(positions)))
    return {"positions": positions, "normals": normals, "colors": colors, "indices": indices}


def encode_model(model: dict[str, Any]) -> tuple[bytes, bytes]:
    """顶点打包成 20 字节，索引转 uint32。"""
    vertices = bytearray()
    for position, normal, color in zip(model["positions"], model["normals"], model["colors"], strict=True):
        vertices += struct.pack("<3f", *position[:3])
        normal_bytes = [max(-127, min(127, round(value * 127))) for value in normal[:3]]
        color_bytes = [max(0, min(255, round(value * 255))) for value in color[:3]]
        vertices += struct.pack("<4b", *(normal_bytes + [0] * (4 - len(normal_bytes))))
        vertices += struct.pack("<4B", *(color_bytes + [255] * (4 - len(color_bytes))))
    indices = struct.pack(f"<{len(model['indices'])}I", *model["indices"])
    return bytes(vertices), indices


def bake(source: pathlib.Path, out: pathlib.Path) -> dict[str, Any]:
    """烘完全部模型，返回索引。"""
    mapping = parse_mapping(source / MAPPING_FILE)
    models: dict[str, dict[str, Any]] = {}
    blob = bytearray()
    for path in sorted(source.glob(MODEL_GLOB)):
        geometry = load_model(path)
        if not geometry["indices"]:
            continue
        vertices, indices = encode_model(geometry)
        models[path.stem] = {
            "vertexOffset": len(blob),
            "vertexCount": len(geometry["positions"]),
            "indexOffset": None,
            "indexCount": len(geometry["indices"]),
            "bounds": _bounds(geometry["positions"]),
        }
        blob += vertices
        models[path.stem]["indexOffset"] = len(blob)
        blob += indices

    buildings = {}
    for name, info in mapping.items():
        layers = info["layers"]
        usable = {
            "base": info["base"] if info["base"] in models else None,
            "layers": [layer if layer in models else None for layer in layers] if layers else None,
        }
        if usable["base"] or (usable["layers"] and any(usable["layers"])):
            buildings[name] = usable

    for name, geometry in (("__box", _box_geometry()), ("__platform", _platform_geometry())):
        vertices, indices = encode_model(geometry)
        models[name] = {
            "vertexOffset": len(blob),
            "vertexCount": len(geometry["positions"]),
            "indexOffset": None,
            "indexCount": len(geometry["indices"]),
            "bounds": _bounds(geometry["positions"]),
        }
        blob += vertices
        models[name]["indexOffset"] = len(blob)
        blob += indices

    out.mkdir(parents=True, exist_ok=True)
    (out / "models.bin").write_bytes(bytes(blob))
    index = {"models": models, "buildings": buildings, "vertexBytes": VERTEX_BYTES}
    (out / "models.json").write_text(json.dumps(index, separators=(",", ":")), encoding="utf-8")
    return index


def _box_geometry(
    size: tuple[float, float, float] = (1.0, 1.0, 1.0), center: tuple[float, float, float] = (0.0, 0.5, 0.0)
) -> dict[str, Any]:
    """生成一个轴对齐立方体，供没有模型的建筑占位。"""
    sx, sy, sz = (value / 2 for value in size)
    cx, cy, cz = center
    corners = [
        (cx - sx, cy - sy, cz - sz),
        (cx + sx, cy - sy, cz - sz),
        (cx + sx, cy + sy, cz - sz),
        (cx - sx, cy + sy, cz - sz),
        (cx - sx, cy - sy, cz + sz),
        (cx + sx, cy - sy, cz + sz),
        (cx + sx, cy + sy, cz + sz),
        (cx - sx, cy + sy, cz + sz),
    ]
    faces = [(0, 3, 2, 1), (4, 5, 6, 7), (0, 1, 5, 4), (2, 3, 7, 6), (1, 2, 6, 5), (0, 4, 7, 3)]
    positions: list[tuple[float, ...]] = []
    normals: list[tuple[float, ...]] = []
    colors: list[tuple[float, ...]] = []
    indices: list[int] = []
    for face in faces:
        base = len(positions)
        for corner in face:
            positions.append(corners[corner])
            normals.append((0.0, 1.0, 0.0))
            colors.append((1.0, 1.0, 1.0, 1.0))
        indices.extend([base, base + 1, base + 2, base, base + 2, base + 3])
    return {"positions": positions, "normals": normals, "colors": colors, "indices": indices}


def _platform_geometry() -> dict[str, Any]:
    """平台薄板：一格大小、压到很扁。"""
    return _box_geometry((1.0, 0.35, 1.0), (0.0, 0.18, 0.0))


def _bounds(positions: list[tuple[float, ...]]) -> list[float]:
    if not positions:
        return [0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
    lo = [min(point[axis] for point in positions) for axis in range(3)]
    hi = [max(point[axis] for point in positions) for axis in range(3)]
    return [round(value, 3) for value in lo + hi]


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="烘焙 vortex 的建筑模型")
    parser.add_argument("--source", required=True, help="vortex 仓库根目录")
    parser.add_argument("--out", required=True, help="输出目录")
    args = parser.parse_args(argv)
    index = bake(pathlib.Path(args.source), pathlib.Path(args.out))
    size = (pathlib.Path(args.out) / "models.bin").stat().st_size
    usable = sum(1 for info in index["buildings"].values() if info["base"] or any(info["layers"] or []))
    print(f"模型 {len(index['models'])} 个，可渲染建筑 {usable} 种，二进制 {size / 1048576:.2f} MiB")
    return 0


if __name__ == "__main__":
    sys.exit(main())
