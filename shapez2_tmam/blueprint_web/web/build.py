"""把 HTML 外壳、样式、脚本、模型与升级规则拼成一个可双击的单文件网页。

    python -m shapez2_tmam.blueprint_web.web.build --models-source <vortex 仓库> --out dist/blueprint-viewer.html

模型二进制先 gzip 再 base64，页面打开时用 `DecompressionStream` 还原，整包通常 3 MiB 左右。
"""

from __future__ import annotations

import argparse
import base64
import gzip
import io
import json
import pathlib
import sys

from . import bake_models

HERE = pathlib.Path(__file__).resolve().parent
PACKAGE = HERE.parent
TEMPLATE = HERE / "template.html"
SCRIPTS = ("codec.js", "migrate.js", "render.js", "app.js")
RULES_PATH = PACKAGE / "data" / "migration.json"
DEFAULT_CACHE = pathlib.Path(".codex/tmp/blueprint-web/web")


def build(out: pathlib.Path, source: pathlib.Path | None = None, cache: pathlib.Path = DEFAULT_CACHE) -> pathlib.Path:
    """产出单文件网页，返回输出路径。"""
    if source is not None:
        bake_models.bake(source, cache)
    blob_path = cache / "models.bin"
    index_path = cache / "models.json"
    if not blob_path.exists() or not index_path.exists():
        raise SystemExit(f"缺少烘焙结果 {blob_path}，先用 --models-source 指定 vortex 仓库生成")

    buffer = io.BytesIO()
    with gzip.GzipFile(fileobj=buffer, mode="wb", compresslevel=9, mtime=0) as stream:
        stream.write(blob_path.read_bytes())
    models = (
        "const MODEL_INDEX = " + index_path.read_text(encoding="utf-8") + ";\n"
        "const MODEL_BLOB_GZIP = \"" + base64.b64encode(buffer.getvalue()).decode("ascii") + "\";"
    )
    rules = (
        "window.MIGRATION_RULES = "
        + json.dumps(json.loads(RULES_PATH.read_text(encoding="utf-8")), ensure_ascii=False, separators=(",", ":"))
        + ";"
    )

    html = TEMPLATE.read_text(encoding="utf-8")
    html = html.replace("/*__CSS__*/", (HERE / "style.css").read_text(encoding="utf-8"))
    html = html.replace("/*__RULES__*/", rules)
    html = html.replace("/*__MODELS__*/", models)
    for name in SCRIPTS:
        html = html.replace(f"/*__{name.split('.')[0].upper()}__*/", (HERE / name).read_text(encoding="utf-8"))

    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(html, encoding="utf-8", newline="\n")
    return out


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="生成单文件蓝图网页")
    parser.add_argument("--out", default=".codex/tmp/deliverables/blueprint-viewer.html", help="输出 HTML 路径")
    parser.add_argument("--models-source", help="vortex 仓库根目录，给了就重新烘焙模型")
    parser.add_argument("--cache", default=str(DEFAULT_CACHE), help="模型烘焙缓存目录")
    args = parser.parse_args(argv)
    out = build(
        pathlib.Path(args.out),
        pathlib.Path(args.models_source) if args.models_source else None,
        pathlib.Path(args.cache),
    )
    print(f"已生成 {out}（{out.stat().st_size / 1048576:.2f} MiB）")
    return 0


if __name__ == "__main__":
    sys.exit(main())
