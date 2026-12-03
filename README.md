English | [简体中文](README.zh-CN.md)

# ShapezToolkit

A unified toolkit for **Shapez 1** and **Shapez 2**, with a particular focus on **Shapez 2 True Make Anything Machine (TMAM)** theory, multi-tool verification, synthesis algorithms, and native in-game blueprint compilation.

`main.py` at the repository root provides a single CLI entry point; each feature package keeps its own Python modules, documentation, and local (git-ignored) data.

## Core Pipeline (Shapez 2 TMAM)

The Shapez 2 TMAM stack is organized around a four-stage **theory-first** pipeline:

```text
1. Theory (Source of Truth)
   shapez2_tmam/docs/theory/{en,zh}/ + docs/papers/{en,zh}/   (7 bilingual papers)
   shapez2_tmam/docs/proofs/                                   (complete derivation & reference volumes)
        │
        ▼
2. Multi-Tool Verification (Use whichever tool is fastest & strongest)
   Python / Rust  (synthesis/*_audit.py, _*.rs)                (exhaustive finite tables, counterexample search)
   Lean 4         (shapez2_tmam/formal/)                       (pure-symbolic core theorems & boundary proofs)
        │
        ▼
3. Synthesis Algorithms (Python)
   shapez2_tmam/synthesis/                                     (physics model, Solver4/6, constructive recipes)
        │
        ▼
4. Blueprint Compilation & In-Game Delivery
   shapez2_tmam/circuits/                                      (algorithm → native gate netlist → factory assembly)
   shapez2_tmam/blueprint_web/                                 (blueprint v1–v5 codec, migration & web viewer)
   shapez2_tmam/blueprints/                                    (game-importable .spz2bp catalogs & acceptance)
```

See [shapez2_tmam/README.md](shapez2_tmam/README.md) for the full Shapez 2 guide.

## Repository Map

| Directory | Contents |
|---|---|
| [shapez2_tmam](shapez2_tmam/README.md) | **Shapez 2 TMAM**: bilingual papers & proofs, Lean/Python/Rust verification, Python synthesis solvers, native circuit/factory blueprint compiler, Mari reference model, and [blueprint web tool](shapez2_tmam/blueprint_web/README.md) |
| [shapez1_tmam](shapez1_tmam/README.md) | **Shapez 1 TMAM**: shape decomposition, tick-by-tick save circuit verifier, shape library, and verification logs |
| [shapez1_mods](shapez1_mods/README.md) | **Shapez 1 Mods**: mod.io batch sync, local version cleanup, and QQBot group file publishing |
| [shapez1_puzzles](shapez1_puzzles/README.md) | **Shapez 1 Puzzles**: Steam auth token acquisition, puzzle downloads, offline query, and CSV export |
| [common](common/README.md) | Shared utilities: local path settings, HTTP downloads, and atomic JSON writes |

## Quick Start

Core features require **Python 3.10+** and use only the Python standard library. (Rebuilding Shapez 2 PDFs or cascade diagrams requires optional docs dependencies: `pip install -e ".[docs]"`.)

Run commands from the repository root:

```bash
python main.py --help
python main.py tmam2 synth "CuCu----:Cu------" --quadrants 4
python main.py tmam2 blueprint --list
python main.py tmam2 web --decode blueprint.spz2bp
python main.py tmam2 mari CuCuCuCu
python main.py tmam solve 123
python main.py puzzles show 100
python main.py mods update
```

Local paths are configured in [common/settings.py](common/settings.py). Downloaded mods, puzzles, shape databases, original saves, local tokens, and archived group files remain git-ignored.

## Formatting & Static Checks

Run from the repository root:

```bash
uvx ruff format main.py
uvx ruff format --check main.py
uvx ruff check --no-cache .
uvx ty check
```

## Heavy-Job Queue & CPU Protection

All heavy local jobs (circuit replay, layout search, batch generation, Lean builds/audits, paper builds) run serially through `scripts/heavy_queue.py` (FIFO queue, **5-minute hard timeout**, Windows Job Object **55% CPU hard cap**, 2-thread child limit, and automatic kill-switch if total system CPU stays ≥ 90% for 3s):

```powershell
python scripts/heavy_queue.py run --name my-job --timeout 300 -- python -u my_task.py
python scripts/heavy_queue.py enqueue --name my-job -- python -u my_task.py
python scripts/heavy_queue.py status
python scripts/heavy_queue.py cancel <job_id> [--kill]
python scripts/heavy_queue.py reap [--dry-run]
```

To inspect long-running tasks on Windows:

```powershell
powershell -NoProfile -File scripts/inspect_task.ps1
python -u scripts/trace_python_task.py --log .codex/tmp/scan.log -- -m <module>
```

## License

This project is licensed under the [MIT License](LICENSE).
