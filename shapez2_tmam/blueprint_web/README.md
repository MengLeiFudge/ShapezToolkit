English | [简体中文](README.zh-CN.md)

# Shapez 2 Blueprint Codec, Upgrader & Web Tool

Offline decoder, version upgrader, and single-file WebGL2 HTML editor/viewer for Shapez 2 blueprints (`.spz2bp`), covering wrapper formats `1..5` up to game version `1.2.0-rc3` (`V = 1138`).

## CLI Commands

Run from the repository root:

| Task | Command |
|---|---|
| Inspect blueprint structure & stats | `python main.py tmam2 web --decode blueprint.spz2bp` |
| Upgrade to latest supported version (`V=1138`, wrapper 5) | `python main.py tmam2 web --upgrade blueprint.spz2bp --output-dir out/` |
| Batch-verify decode, round-trip & upgrade | `python main.py tmam2 web --verify <dir>` |
| Rebuild building ID catalog from local game install | `python main.py tmam2 web --sync-catalog "D:/Steam/steamapps/common/shapez 2"` |
| Build standalone single-file HTML viewer/editor | `python main.py tmam2 web --build-web` |

## Single-File Web App (`web/`)

`python main.py tmam2 web --build-web` bundles `web/` into a standalone, offline HTML file (default: `.codex/tmp/deliverables/blueprint-viewer.html`, ~2.6 MiB) with WebGL2 3D preview, selection, move/rotate/layer editing, place/delete, undo/redo, collision checks, and `.spz2bp` export.

| File | Role |
|---|---|
| `web/codec.js` | `.spz2bp` gzip/base64 codec (`DecompressionStream` / `CompressionStream`) |
| `web/migrate.js` | Upgrade pipeline mirroring `upgrade.py` / `tunnels.py` / `legacy.py` via inlined `data/migration.json` |
| `web/render.js` | WebGL2 renderer, orbit camera, and picking |
| `web/app.js` | UI, entity list, inspector, editing, undo/redo, conflict checks, and export |
| `web/bake_models.py` | Bakes [shapez-vortex](https://github.com/DontMash/shapez-vortex) (MIT) glTF models into compact binary |
| `web/build.py` | Assembles the standalone HTML bundle |

See [README.zh-CN.md](README.zh-CN.md) and [建筑变化与迁移规则.md](建筑变化与迁移规则.md) for detailed migration rules and decompiled source references.
