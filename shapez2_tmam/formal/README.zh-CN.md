[English](README.md) | 简体中文

# 二代 TMAM 形式化核验包（Lean 4）

本目录对应二代 TMAM 主链路的第 2 层（**多工具验证**）中的 Lean 4 形式化分支。

- **技术栈**：Lean 4.34.0、**零 Mathlib**（仅依赖 `Std`）、零 `sorry` / `admit` / `axiom` / `native_decide`。
- **公理审计**：所有公开定理均在 [TMAM/Audit.lean](TMAM/Audit.lean) 中执行 `#print axioms`，仅允许依赖 `{propext, Classical.choice, Quot.sound}`。
- **定位原则**：Lean 仅用于核验**容易藏边界坑的核心纯符号定理与反例**；大表有限枚举（如 `6q5l` 的 69,744 半形分类表）交由 [../synthesis/](../synthesis/README.md) 的 Python / Rust 快速验证器完成，不在 Lean 解释器内展开低效大表穷举。

## 已完成里程碑（1,299 条公理审计通过）

| 阶段 | 覆盖论文 | 核心形式化成果 |
|---|---|---|
| **L1（完成）** | 理论 I（基础物理） | 任意 $n \times H$ 结算稳定性、无晶刻画与标签提升（`make_iff_spatialMake`）、规则 A 归纳、`C–P–C` 排除、四象限 $\mathcal{K}$ 闭包（`four_closure_K`） |
| **L2（完成）** | 理论 II（`4q4l` / `4q5l` / `4qHl`） | 逆堆叠充要条件、尾部标准形与深度界、四/五层及任意高度半形充要判据（`four_half_make_iff_arb`）、支柱列 $S=B$、四层 1 针 / 五层 2 针紧确界、任意高度完整求解等价（`solveFourArb_iff_spatialMake`） |
| **L3a（完成）** | 理论 III（`6q4l`） | 三列半形充要判据、任意宽度四层 $\mathcal{K}$ 闭包（`four_layer_closure_K`）、任意跨度四层条带充要判据（`strip_four_make_iff`）、紧确 1 针界（`six_4l_tail_pin_exact`）与无目录求解等价 |
| **L3b（主体完成）** | 理论 IV（`6q5l`） | 192 种非 $\mathcal{K}$ 悬浮骨架（定理 3.1）、`04-21` 切割稳定与失稳充要刻画（`sixFive_cut_stable`、`sixFive_unstable_iff`）、精确 69,744 归一键基数（`bidirectionalFailLeft65_exact_card_69744`）、无条件紧确 2 针界（`six_5l_tail_pin_exact`）与求解器归约（`solveSixFive_iff_of_half`） |
| **L4（核心纯符号核验完成）** | 理论 V、VII（任意 $n \times H$） | 理论 V 定理 1.1 全两条（`general_closure_K_of_le_four`、`general_five_layer_cut_stable` + `12q5l` 仅规则 A 反例）、命题 1.2 全奇偶宽度无条件版（`general_ten_six_unstable_cut`，`10 ≤ n, 6 ≤ H`）、定理 3.2 零尾针化与 $p_{\min}(T)\le H-2$、定理 4.1 精确上料分解与 `Cc`/`C.` 不对称见证；理论 VII 定理 4.3 逐层辅助分量容量、$4m$ 宽度下界链路与四象限交替 $(PS)^9$ 归约 |

## 构建与公理审计

经本机 FIFO 队列运行（5 分钟硬超时、55% CPU 封顶）：

```powershell
python scripts/heavy_queue.py run --name formal-audit --timeout 300 -- powershell -NoProfile -Command "Set-Location shapez2_tmam\formal; lake build TMAM TMAM.Audit; lake env lean TMAM/Audit.lean"
```
