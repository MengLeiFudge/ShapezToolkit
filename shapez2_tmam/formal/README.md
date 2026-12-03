English | [简体中文](README.zh-CN.md)

# Shapez 2 TMAM Formal Verification (Lean 4)

This package is part of Stage 2 (**Multi-Tool Verification**) of the Shapez 2 TMAM pipeline.

- **Tooling**: Lean 4.34.0, **zero Mathlib** (`Std`-only), zero `sorry`, `admit`, `axiom`, or `native_decide`.
- **Axiom budget**: Every exported theorem is audited by `#print axioms` in [TMAM/Audit.lean](TMAM/Audit.lean) and allowed to depend **only** on `{propext, Classical.choice, Quot.sound}`.
- **Scope principle**: Lean is used **strictly for pure-symbolic core theorems and subtle boundary counterexamples** where manual proofs can easily miss edge cases. Large finite-table enumerations (such as the 69,744 `6q5l` half-shape table) are verified by the fast Python/Rust solvers in [../synthesis/](../synthesis/README.md) rather than inside the Lean kernel interpreter.

## Verified Milestones (1,299 Audited Theorems)

| Milestone | Paper Coverage | Key Formalized Theorems |
|---|---|---|
| **L1 (Complete)** | Paper I (Foundations) | Parameterized $n \times H$ settlement stability (`settlement_stable_of_no_cycle`), crystal-free characterization, label lifting (`make_iff_spatialMake`), Rule A induction (`make_implies_A`), `C–P–C` exclusion, 4-quadrant $\mathcal{K}$-closure (`four_closure_K`) |
| **L2 (Complete)** | Paper II (`4q4l`, `4q5l`, `4qHl`) | Stack inverse (`stackAppend_iff_appendable`), tail normal form & depth bound, 4L/5L & arbitrary-$H$ half-shape iff (`four_half_make_iff_arb`), supported column $S = B$, tight 1-pin (4L) & 2-pin (5L) bounds, arbitrary-$H$ complete solver (`solveFourArb_iff_spatialMake`) |
| **L3a (Complete)** | Paper III (`6q4l`) | 3-column half-shape iff (`six_four_half_spatialMake_iff`), arbitrary-width 4-layer $\mathcal{K}$-closure (`four_layer_closure_K`), arbitrary-span strip iff (`strip_four_make_iff`), tight 1-pin bound (`six_4l_tail_pin_exact`) & catalog-free solver (`solveSixFour_iff_spatialMake`) |
| **L3b (Core Theorems Complete)** | Paper IV (`6q5l`) | All 192 non-$\mathcal{K}$ suspended skeletons (`nonKSkeletonHalf65_make`), `04-21` unstable cut/swap invariance (`sixFive_cut_stable`, `sixFive_unstable_iff`), exact 69,744 normalized candidate cardinality (`bidirectionalFailLeft65_exact_card_69744`), unconditional tight 2-pin bound (`six_5l_tail_pin_exact`) & solver reduction (`solveSixFive_iff_of_half`) |
| **L4 (Core Symbolic Verified)** | Papers V & VII (Arbitrary $n \times H$) | Paper V Thm 1.1 (`general_closure_K_of_le_four`, `general_five_layer_cut_stable` + `12q5l` rule-A counterexample), Prop 1.2 (`general_ten_six_unstable_cut` for all $n \ge 10, H \ge 6$), Thm 3.2 (`general_min_tail_pin_le_height_sub_two`), Thm 4.1 (`general_feed_decomp`, `Cc`/`C.` port asymmetry); Paper VII Thm 4.3 (`forced_layer_auxiliary_capacity`), $4m$ width chain (`ForcedWordBounds`), and 4q alternating $(PS)^9$ reduction (`FourAlternatingBound`) |

## Build & Axiom Audit

Run through the repository's FIFO heavy-job queue (5-minute hard timeout, 55% CPU cap):

```powershell
python scripts/heavy_queue.py run --name formal-audit --timeout 300 -- powershell -NoProfile -Command "Set-Location shapez2_tmam\formal; lake build TMAM TMAM.Audit; lake env lean TMAM/Audit.lean"
```
