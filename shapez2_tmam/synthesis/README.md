English | [简体中文](README.zh-CN.md)

# Shapez 2 TMAM Synthesis Algorithms (Python) & Fast Audits

This package implements Stage 3 (**Synthesis Algorithms**) and the fast Python/Rust half of Stage 2 (**Multi-Tool Verification**) for Shapez 2 TMAM.

Given any even quadrant count $n \ge 2$ and shared process height cap $H \ge 2$, it outputs verified step-by-step manufacturing certificates (`Recipe`) from crystal-free single-layer base inputs.

## CLI Usage

Run from the repository root:

```bash
python main.py tmam2 synth "CuCu----:Cu------" --quadrants 4
python main.py tmam2 synth --complete --height 4 -- "P---P---:Cu------:crCu--Cu"
python main.py tmam2 synth --complete --quadrants 6 --height 4 -- "P-----P-----:Cu----------:crCuCu--CuCu"
python -m shapez2_tmam.synthesis "CuCu----:Cu------" --quadrants 4
```

- `--quadrants`: even quadrant count (default `4`).
- `--height`: shared height cap throughout preparation and assembly (default `5`).
- `--complete`: enables complete bounded backward search (`4q` arbitrary height, `6q4l`, `6q5l`).
- `--instructions`: emits 6-slot destructive instructions for `4q5l` / `6q5l`.
- Exit codes: `0` (`solved`), `2` (`unsolvable`), `3` (`unknown`).

## Python API

```python
from shapez2_tmam.synthesis import Rules
from shapez2_tmam.synthesis.construct import Constructor
from shapez2_tmam.synthesis.orientation import optimize_rotations

rules = Rules(quadrants=4)
target = rules.parse("CuCu----:Cu------")
result = Constructor(rules).construct(target)
if result.recipe is not None:
    for step in optimize_rotations(result.recipe).steps():
        print(step)
```

## Key Components

| Area | Modules | Role |
|---|---|---|
| Physics & Recipes | `physics.py`, `recipe.py`, `orientation.py` | Parameterized local physics (`Rules`), recipe trees, register scheduling, and rotation optimization |
| Constructive Builders | `construct.py`, `corners.py`, `supported_column.py`, `prefix_closure.py` | Crystal-free layering, rectangular parallel crystallization, 4q/6q corner & half builders, minimal prefixes |
| Complete Solvers | `solver4.py`, `solver6.py`, `stack_reduction.py`, `stack_plan.py` | Bounded backward solvers (`4qHl`, `6q4l`, `6q5l`), stacking reductions, and exact feed plans |
| Fast Audits (Python / Rust) | `specialized4*.py`, `_specialized_*.rs` | High-speed finite-table census, tail-pin classification, and cross-checked Rust/Python verification |

For full algorithm details, instruction formats, and proof cross-references, see [README.zh-CN.md](README.zh-CN.md) · [Blueprints](../blueprints/README.md) · [Back to Shapez 2 TMAM](../README.md).
