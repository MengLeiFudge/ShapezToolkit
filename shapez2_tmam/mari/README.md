English | [简体中文](README.zh-CN.md)

# Mari 4q5l TMAM Controller — Python Combinational Model

This package reverse-engineers the wire-level combinational logic of Mari's external 4-quadrant, 5-layer TMAM controller into a traceable Python model (28,097 named nodes, 30,703 output slots, 51 factory transmitter commands, 6 candidate iterations).

> **Key result**: Under the original package's default direct-target configuration, the 6-candidate controller is **provably incomplete**. The [full-layer gap counterexample](../docs/proofs/09-sources.md#s09-03) exhibits a legally constructible target excluded by all 6 candidates. `matched` denotes virtual wire agreement only; `no_candidate` does not mean unconstructible.

## CLI & Python Usage

Requires Python 3.10+ (standard library only). Run from the repository root:

```bash
python main.py tmam2 mari CuCuCuCu
python main.py tmam2 mari --iteration 3 CuCuCuCu
python main.py tmam2 mari -- --Cu----
```

```python
from shapez2_tmam.mari import Mari, Shape

machine = Mari()
target = Shape.from_key("CuCuCuCu")
answer = machine.solve(target)
one_candidate = machine.candidate(target, 3)
```

## Module Overview

| File | Role |
|---|---|
| [shapes.py](shapes.py) | Physical shape operations translated from `ShapeLogic` / `ShapeOperation*` |
| [signals.py](signals.py) | `Null`, `Conflict`, integer, color, and shape signals + virtual gates |
| [ports.py](ports.py) | Verified port geometry for 38 controller building types |
| [blueprint.py](blueprint.py) | Verifies archive SHA-256, extracts wiring & short-range port races into `equations.json` |
| [equations.json](equations.json) | Extracted combinational netlist (not an answer lookup table) |
| [assembly.py](assembly.py) | Direct P80 final-assembly expression (4-corner swap, optional pin, 5-stage stack) |
| [solver.py](solver.py) | Topological evaluator selecting the lowest matching candidate (`1..6`) |

Daily evaluation uses `equations.json` directly and does not require the original zip. To re-extract from `shapez2_tmam/data/group_files/Mari的TMAM.zip`, call `shapez2_tmam.mari.blueprint.export(...)`. See [README.zh-CN.md](README.zh-CN.md) for full details and combinational boundaries.
