English | [简体中文](README.zh-CN.md)

# Shapez 1 TMAM

Analysis, decomposition, and tick-by-tick save circuit verification for Shapez 1 True Make Anything Machines. Each analyzed machine has its own subdirectory; shared save decoding, signal semantics, and tick execution live at this package root.

## Machines & Directories

| Directory | Contents |
|---|---|
| [bugfix_20210622](bugfix_20210622/README.md) | `TMAM-BugFix-20210622` (formerly `CTMAM`): missed shape codes, fault analysis, and verification records |
| [xianyu_20221129](xianyu_20221129/README.md) | `TMAM-XianYu-20221129` (formerly `XianYu2`): Python decomposer, controller, general logic, and verification records |
| [nabi_20221128](nabi_20221128/README.md) | `TMAM-Nabi-20221128` (`v7f`): tick-by-tick pulse instruction audit, cache timing, and no-output list |
| `comparison/` | Local cross-machine comparison reports (git-ignored) |
| `data/shapes/` | Local shared shape CSV & `shapes.json` reference database (git-ignored) |

## Shared Modules

- [tmam_circuit.py](tmam_circuit.py): read-only save decoder, circuit extractor, and per-machine I/O coordinates.
- [tmam_signals.py](tmam_signals.py): Shapez 1 wire signal and shape operation semantics.
- [tmam_verify.py](tmam_verify.py): incremental tick execution, full-state cycle detection, and batch verification runner.

## Commands

Run from the repository root:

```bash
# Offline structural decomposition (no save or database required)
python main.py tmam solve 123

# Full 65,536-structure tick-by-tick save verification (requires local saves + shapes.json)
python main.py tmam verify --machine BugFix-20210622 --saves "<saves_dir>"
python main.py tmam verify --machine XianYu-20221129 --saves "<saves_dir>"

# Nabi v7f pulse-instruction audit
python main.py tmam verify-v7f --save "<savegame.bin>"
```

See [README.zh-CN.md](README.zh-CN.md) for full verification details and local data layout.
