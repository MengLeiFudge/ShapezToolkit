English | [简体中文](README.zh-CN.md)

# Shapez 2 TMAM Blueprint Catalog

Game-importable native `SHAPEZ2-4` blueprints (`.spz2bp`) and paired channel/timing specifications (`.json`). New 4-quadrant, 5-layer factory blueprints follow the design and acceptance contract in [整厂约定.md](整厂约定.md).

## Catalog Structure

Preserve the directory hierarchy when importing into the in-game blueprint library:

| Folder | Contents |
|---|---|
| `电路/` (Circuits) | Virtual workcells, `cell-at` readers, layer-by-layer controllers, stage writers, column scanners, base-order decoders, and previous-gen 4q5l full controller |
| `实体/` (Physical Lines) | Single-layer base generators, layer-by-layer lines, programmable train-fed stages, 3×3 shape processing, 6-slot buffers, and crystallizers |
| `配料/` (Feed Mixing) | Single-material to 12-wagon mixed-train transfer depots and stage receivers |
| `火车/` (Trains) | Single-wagon shape and fluid train depots, loaders, and unloaders |
| `验收/` (Acceptance) | Verification suites and acceptance testbenches |

## Regeneration Commands

Run from the repository root:

```bash
python main.py tmam2 blueprint --list
python main.py tmam2 blueprint --all
```

For the full per-blueprint catalog table and handshaking protocol, see [README.zh-CN.md](README.zh-CN.md) · [Circuits Compiler](../circuits/README.md) · [Back to Shapez 2 TMAM](../README.md).
