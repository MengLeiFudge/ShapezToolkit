[English](README.md) | 简体中文

# Mari 四象限五层 TMAM 的 Python 模型

本目录把外部 Mari 主控的实际接线提取为可追溯的 Python 组合模型（28,097 个具名节点、30,703 个输出槽、51 路工厂指令、6 种候选迭代）。

排除含全空层的图形后，原包默认六候选主控仍未覆盖全部可制作目标。一个各层均有材料的五层目标可合法制作，但四个旋转朝向在 `save_flood_color` 两档下均无候选命中。`matched` 表示虚拟重建吻合。[反例与核验](../docs/proofs/09-sources.md#s09-06)

Mari 已通过枚举得到所有带全空层的可制作图形的制作方案，目前对应的游戏内蓝图尚未做出。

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
