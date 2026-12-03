English | [简体中文](README.zh-CN.md)

# Shapez 2 Native Circuit & Factory Compiler

This package implements Stage 4 (**Blueprint Compilation**) of the Shapez 2 TMAM pipeline: translating synthesis algorithms, decoders, criteria, candidate enumerators, 6-slot recipe replay, and physical factory stages into native `SHAPEZ2-4` island blueprints (`.spz2bp`) paired with channel & timing manifests (`.json`).

See [../blueprints/README.md](../blueprints/README.md) for exported catalogs and [../docs/proofs/08-circuits.md](../docs/proofs/08-circuits.md) for circuit timing proofs.

## Architecture Layers

| Layer | Key Modules | Role |
|---|---|---|
| Netlist & Packing | `circuit.py`, `circuit_packing.py`, `tag_palette.py`, `wired_module.py` | Gate netlists, channel allocation, hold-tick bounds, 3×3 platform packing, and verified local wiring |
| Method Compiler | `compiler_frontend/`, `compiler_backend/`, `compile_method.py` | Compiles pure Python synthesis methods directly into compact wired island blueprints |
| Clocks & Control | `sequential_circuit.py`, `register_circuit.py`, `clocked_state.py`, `program_controller.py` | Multi-phase clocks, registers, conditional ROMs, and time-multiplexed controllers |
| Decoders & Criteria | `operation_core.py`, `decoder_circuit.py`, `half_circuit.py`, `prefix_closure_circuit.py`, `pin_*_circuit.py` | Shared virtual processing core, shape decoders, half-shape checks, and 20-slot pin preimage search |
| Factory Assembly | `factory_assembly/`, `recipe_processor.py`, `full_solver_circuit.py` | 6-slot destructive replay, train-fed physical stages, and full 4q5l control assembly |

## Common Commands

Run from the repository root:

```bash
# List all preset blueprint targets
python main.py tmam2 blueprint --list

# Compile specific presets into shapez2_tmam/blueprints/
python main.py tmam2 blueprint decoder-4q5l recipe-processor-4q5l

# Regenerate static gate-count & critical-path reports in shapez2_tmam/reports/
python main.py tmam2 blueprint --reports

# Compile a Python method directly into a wired blueprint
python -m shapez2_tmam.circuits.compile_method shapez2_tmam/synthesis/layer_methods.py append_five --channel-base 1700020 --output append_five.spz2bp
```

For full wiring conventions, multi-field compilation flags, and module tables, see [README.zh-CN.md](README.zh-CN.md) · [Blueprints](../blueprints/README.md) · [Back to Shapez 2 TMAM](../README.md).
