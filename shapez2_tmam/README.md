English | [简体中文](README.zh-CN.md)

# Shapez 2 TMAM: Theory, Verification, Synthesis & Blueprints

This package develops a complete **theory-first** pipeline for Shapez 2 True Make Anything Machines (TMAM), spanning mathematical foundations, multi-tool verification, Python synthesis algorithms, and native in-game circuit/factory blueprint generation.

## Four-Stage Pipeline

```text
[1. Theory]        docs/theory/{en,zh}/ + docs/papers/{en,zh}/ + docs/proofs/
                   7 bilingual papers (physics, 4q, 6q4l, 6q5l, general n×H, wide frontiers, cascades & bounds)
                         │
                         ▼
[2. Verification]  Python / Rust (synthesis/*_audit.py, _*.rs)  ← exhaustive finite tables & counterexample search
                   Lean 4        (formal/)                      ← pure-symbolic core theorems (zero Mathlib, 1,299 audited theorems)
                         │
                         ▼
[3. Algorithms]    synthesis/    (Python standard library)      ← physics rules, Solver4/Solver6, recipe & instruction export
                         │
                         ▼
[4. Blueprints]    circuits/      (algorithm → native wire netlists → 3×3 platform & factory assembly)
                   blueprint_web/ (SHAPEZ2 v1–v5 codec, version migration & web viewer)
                   blueprints/    (game-importable .spz2bp catalogs & acceptance suites)
```

> **Verification principle**: Theory is the core. Code (Python, Rust, Lean 4) exists to ensure the theory is airtight — we use whichever tool is fastest and most effective for each claim (Python/Rust for finite enumerations and counterexample search; Lean 4 for tricky symbolic theorems and subtle boundary conditions).

## Engineering Balance: Online Rules vs. Partial Tables

A TMAM can be built in many ways — from tabulating every shape (exponential footprint, unbuildable in-game) to zero-table pure online enumeration (compact ROM, but severe worst-case latency). Our goal is a **simple, in-game reproducible circuit** that sits at the **Pareto sweet spot between platform footprint and worst-case solving speed**:

- **Keep structural logic online**: half-shape checks, minimal prefix closure, and physical replay are lightweight and stay as combinational/sequential logic.
- **Tabulate only the high-branching local bottleneck**: e.g. per-column pin-preimage sources (`word → (keep, extra)`), compressed to the exact witness set needed. For arbitrary height (`4qHl`), the same principle generalizes from a fixed-height column ROM to a constant-size per-layer transition table plus algebraic pruning ($p_{\min}(T) \le H - 2$).

For example, in `4q5l`, adding just **171 extra single-column ROM rows** (+684 compute entities, +1–2 platforms) cuts worst-case `I4` attempts by **128×** and slowest unsolvable rejection by **2.7×**:

| Scheme | Gates | Source ROM Rows | Total Entities | Est. `3×3` Platforms (60%–75% 3D) | `I3 / I4` Max Attempts | Slowest Reject |
|---|---:|---:|---:|---:|---:|---:|
| R2 Baseline (no time-multiplexing) | 22,202 | 229 | 32,757 | 55–82 | 2,122 / 8,727 | 194,811 |
| R3 Single-lane + Generic Mask Table | 5,805 | 58 | 8,167 | 17–29 | 4,240 / 22,762 | 55,858 |
| **R3 Single-lane + Exact Column-Word Table (Recommended)** | **6,147** | **229** | **8,851** | **18–31** | **2,122 / 177** | **20,517** |
| R3 Dual-lane + Exact Column-Word Table | 7,111 | 229 | 10,217 | 21–35 | 2,122 / 177 | 20,517 |
| R3 Quad-lane + Exact Column-Word Table | 8,829 | 229 | 12,575 | 25–42 | 2,122 / 177 | 20,517 |

## Directory Layout

### Core Four-Stage Directories

| Stage | Directory | Role |
|---|---|---|
| 1. Theory | [docs/](docs/README.md) | 7 bilingual papers ([English](docs/papers/en/) / [Chinese](docs/papers/zh/)), scope guides (`4q4l`–`general`), and full reference proof volumes |
| 2. Verification | [formal/](formal/README.md) | Zero-Mathlib Lean 4.34.0 formalization of core symbolic theorems across Papers I–V & VII (only `{propext, Classical.choice, Quot.sound}`) |
| 3. Algorithms | [synthesis/](synthesis/README.md) | Parameterized physics (`Rules`), constructive builders, `Solver4`/`Solver6`, recipe export, and Rust/Python audit tools |
| 4. Blueprints | [circuits/](circuits/README.md) | Native Shapez 2 wire-gate netlist compiler, 3×3 platform packing, clocked control, and physical factory assembly |
| 4. Blueprints | [blueprint_web/](blueprint_web/README.md) | Shapez 2 blueprint wrapper v1–v5 codec, version upgrade rules, and single-file web viewer |
| 4. Blueprints | [blueprints/](blueprints/README.md) | Game-importable `SHAPEZ2-4` blueprint catalogs (trains, feeds, physical lines, circuits, acceptance) |

### Reference Models & Generated Snapshots

| Directory | Role |
|---|---|
| [mari/](mari/README.md) | Mari’s 51-command 4q5l controller model, with a missed target even without empty layers. Mari obtained the full-empty-layer recipes by enumeration. Their in-game blueprint has yet to be built. |
| [examples/](examples/README.md) | Representative target recipes (`.md` / `.json`) and `18q17l` cascade step diagrams |
| [reports/](reports/README.md) | Static gate-count and critical-path reports for compiled 4q control netlists |
| `data/` | Local git-ignored reference archive (retains only `Mari的TMAM.zip` needed by `mari/`) |

## Reading by Scope

| Scope | Guide | Summary |
|---|---|---|
| `4q4l` | [docs/4q4l.md](docs/4q4l.md) | Local half-shape criterion, catalog-free Python backward solver, tight 1-pin bound |
| `4q5l` | [docs/4q5l.md](docs/4q5l.md) | Complete finite synthesis, tight 2-pin bound, and 4-frame native circuit compiler |
| `6q4l` | [docs/6q4l.md](docs/6q4l.md) | 3-column local half-shape criterion, arbitrary-span strips, tight 1-pin bound |
| `6q5l` | [docs/6q5l.md](docs/6q5l.md) | 192 suspended skeletons, unstable cut/swap classification, 69,744 half catalog, tight 2-pin bound |
| `general` | [docs/general.md](docs/general.md) | Arbitrary even/odd $n \times H$ phase boundaries, zero-pin elimination, exact feed decomposition, cascades & $4m$ bounds |

## Common Commands

Run from the repository root:

```bash
# Synthesize a shape and emit step-by-step recipes or 6-slot instructions
python main.py tmam2 synth "CuCu----:Cu------" --quadrants 4
python main.py tmam2 synth --complete --production --instructions -- "CuCu----:Cu------"

# List or compile native circuit blueprints and static netlist reports
python main.py tmam2 blueprint --list
python main.py tmam2 blueprint --reports

# Decode, upgrade, or verify Shapez 2 blueprints
python main.py tmam2 web --decode blueprint.spz2bp

# Evaluate Mari's external 6-candidate controller model
python main.py tmam2 mari CuCuCuCu

# Rebuild English or Chinese theory PDFs (requires pip install -e ".[docs]")
python main.py tmam2 paper --all --lang en
python main.py tmam2 paper --all --lang zh
```
