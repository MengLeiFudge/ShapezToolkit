[English](README.md) | 简体中文

# Mari 四象限五层 TMAM 的 Python 模型

本目录把外部 Mari 主控的实际接线提取为可追溯的 Python 组合模型（28,097 个具名节点、30,703 个输出槽、51 路工厂指令、6 种候选迭代）。

> **核心结论**：原包默认目标直通配置下，六候选算法已被证明**不全覆盖**。[整层空隙反例](../docs/proofs/09-sources.md#s09-03)给出一个合法可制作目标并统一排除全部六条候选路径。`matched` 仅表示虚拟匹配，`no_candidate` 不表示目标不可制作。完整调查记录见 [参考卷 09](../docs/proofs/09-sources.md#s09-01)。

## 使用方式

Python 3.10+ 标准库，在仓库根目录调用：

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

## 实现层次

| 文件 | 职责 |
|---|---|
| [shapes.py](shapes.py) | 对照游戏 `ShapeLogic` / `ShapeOperation*` 翻译物理操作 |
| [signals.py](signals.py) | Null、Conflict、整数、颜色和图形信号及虚拟加工器 |
| [ports.py](ports.py) | 38 类主控建筑端口几何定义 |
| [blueprint.py](blueprint.py) | 校验原包 SHA-256 指纹，恢复几何接线与端口竞争并导出 `equations.json` |
| [equations.json](equations.json) | 原蓝图导出的组合方程网表（不是答案表） |
| [assembly.py](assembly.py) | P80 最终拼合直接表达式（四角交换、可选顶针、五级堆叠） |
| [solver.py](solver.py) | 按拓扑顺序求值并选取最小匹配候选编号（1～6） |

日常求值直接读取 `equations.json`，无需原包；如需从本机保留的 `shapez2_tmam/data/group_files/Mari的TMAM.zip` 重新提取，调用 `shapez2_tmam.mari.blueprint.export(...)`（仅接受 SHA-256 `573cfd23dcd0149fd77279ce86287f19c04e1c3485d87b1a9b27ee4aaeeb89cd`）。
