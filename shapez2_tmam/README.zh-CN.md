[English](README.md) | 简体中文

# 二代 TMAM：理论、验证、算法与游戏蓝图

本包围绕**理论为核心**构建了完整的 Shapez 2 TMAM（全图形万能制造机）四层链路，从数学定理出发，经多工具验证确保无误，自然导出 Python 合成算法，再通过电路编译与装配规则生成可直接导入游戏的蓝图。

## 四层主链路

```text
[① 理论核心]    docs/theory/{zh,en}/ + docs/papers/{zh,en}/ + docs/proofs/
                7 篇中英双语论文（物理与稳定、4q、6q4l、6q5l、任意宽高、宽图前沿、级联与下界）
                      │
                      ▼
[② 多工具验证]  Python / Rust（synthesis/*_audit.py, _*.rs） ← 有限分类表穷举、全量核验、反例搜索
                Lean 4       （formal/）                     ← 仅验易藏边界坑的核心纯符号定理（零 Mathlib，1,299 条公理审计）
                      │
                      ▼
[③ 合成算法]    synthesis/   （Python 标准库）                ← 物理规则、Solver4/Solver6、构造器与配方/指令导出
                      │
                      ▼
[④ 游戏蓝图]    circuits/      （算法 → 原生信号门网表 → 3×3 大平台装箱与实体工道装配）
                blueprint_web/ （SHAPEZ2 封装 1..5 编解码、版本迁移与网页预览）
                blueprints/    （可直接导入游戏的 .spz2bp 图册与验收）
```

> **验证原则**：理论为核心；Python、Rust 与 Lean 4 都是确保理论正确的手段——**哪个快、哪个合适就用哪个**（大表枚举与搜索用 Python/Rust，容易藏边界坑的纯符号定理用 Lean 4 定向核验）。

## 工程平衡：在线推演与部分打表的权衡

TMAM 的实现并非只有一条路：一端是“全图形打表”（体积指数爆炸，游戏内无法落地），另一端是“零打表纯理论遍历”（ROM 极小，但最坏搜索耗时与拒单极慢）。我们的目标是**运算简单、游戏内易于复刻**的电路——也就是在**占地（平台数/器件数）与效率（最坏尝试/拒单耗时）之间找到可量化的最优平衡点**：

- **低开销的结构判据留给在线逻辑**：如半形判定、最小前缀闭包与物理复演，直接由组合/时序电路实时计算；
- **只对高分支的局部瓶颈做部分打表**：例如把单列顶针逆像压成精确见证 ROM（固定层数用单列词表；任意层 `4qHl` 则推广为与高度 $H$ 无关的常数规模逐层转移表 + $p_{\min}(T) \le H - 2$ 代数剪枝）。

以 `4q5l` 为例：在单通道时序复用的基础上，仅把来源 ROM 从 58 行通用掩码表扩充到 **229 行精确列词表**（仅增 +684 器件、+1～2 块 `3×3` 平台），就把 `I4` 最坏尝试次数压缩 **128 倍**、最慢不可制作拒单压缩 **2.7 倍**：

| 方案 | 逻辑门 | 来源 ROM 行 | 总计算器件 | 预计 `3×3` 大平台（60%–75% 3D） | `I3 / I4` 最大尝试 | 最慢不可制作拒单 |
|---|---:|---:|---:|---:|---:|---:|
| R2 基线（未做时序复用） | 22,202 | 229 | 32,757 | 55–82 块 | 2,122 / 8,727 | 194,811 |
| R3 单通道 + 通用掩码表 | 5,805 | 58 | 8,167 | 17–29 块 | 4,240 / 22,762 | 55,858 |
| **R3 单通道 + 精确列词表（推荐）** | **6,147** | **229** | **8,851** | **18–31 块** | **2,122 / 177** | **20,517** |
| R3 双通道 + 精确列词表 | 7,111 | 229 | 10,217 | 21–35 块 | 2,122 / 177 | 20,517 |
| R3 四通道 + 精确列词表 | 8,829 | 229 | 12,575 | 25–42 块 | 2,122 / 177 | 20,517 |

## 目录结构

### 四层核心目录

| 阶段 | 目录 | 定位与内容 |
|---|---|---|
| ① 理论 | [docs/](docs/README.md) | 7 篇双语论文（[中文](docs/papers/zh/) / [English](docs/papers/en/)）、五种范围导览与完整参考证明卷 |
| ② 验证 | [formal/](formal/README.md) | 零 Mathlib 的 Lean 4.34.0 纯符号核心定理核验包（覆盖理论 I–V 及 VII 核心定理，仅依赖三大标准公理） |
| ③ 算法 | [synthesis/](synthesis/README.md) | 参数化物理模型（`Rules`）、构造器、`Solver4`/`Solver6`、配方导出及 Rust/Python 核验脚本 |
| ④ 蓝图 | [circuits/](circuits/README.md) | 原生二代信号门网表编译器、3×3 平台装箱、时序控制与实体工道装配 |
| ④ 蓝图 | [blueprint_web/](blueprint_web/README.md) | 二代蓝图封装 1..5 编解码、版本升级规则与单文件网页工具 |
| ④ 蓝图 | [blueprints/](blueprints/README.md) | 可直接导入游戏的 `SHAPEZ2-4` 蓝图册（火车、配料、实体、电路与验收） |

### 外部参考与生成物

| 目录 | 说明 |
|---|---|
| [mari/](mari/README.md) | Mari 4q5l 主控的 51 路组合模型。无全空层的可制作目标也有漏解。Mari 已枚举出全空层图形的制作方案，对应游戏内蓝图尚未做出。 |
| [examples/](examples/README.md) | 代表图形逐步配方（`.md` / `.json`）与 `18q17l` 级联分页图 |
| [reports/](reports/README.md) | 四象限控制电路的静态元件规模与关键路径报告 |
| `data/` | 本机资料目录（Git 忽略；已清理冗余群文件，仅保留 `mari/` 引用的 `Mari的TMAM.zip`） |

## 按范围阅读

| 范围 | 入口 | 已有结果与边界 |
|---|---|---|
| 4 象限 4 层 | [docs/4q4l.md](docs/4q4l.md) | 局部半形判据、无目录 Python 逆推、紧确 1 针界 |
| 4 象限 5 层 | [docs/4q5l.md](docs/4q5l.md) | 完整有限合成、紧确 2 针界与四帧原生电路编译器 |
| 6 象限 4 层 | [docs/6q4l.md](docs/6q4l.md) | 三列半形局部判据、任意跨度条带、紧确 1 针界 |
| 6 象限 5 层 | [docs/6q5l.md](docs/6q5l.md) | 192 种非 $\mathcal{K}$ 骨架、失稳切割/交换刻画、69,744 半形分类与紧确 2 针界 |
| 任意宽高 | [docs/general.md](docs/general.md) | 奇偶宽度物理分界、零尾针化、精确上料分解、任意轮级联与 $4m$ 下界 |

## 常用入口

在仓库根目录通过 `main.py` 统一调用：

```bash
# 通用合成器输出制造步骤或六槽指令
python main.py tmam2 synth "CuCu----:Cu------" --quadrants 4
python main.py tmam2 synth --complete --production --instructions -- "CuCu----:Cu------"

# 查看或重新编译原生电路蓝图及网表报告
python main.py tmam2 blueprint --list
python main.py tmam2 blueprint --reports

# 解析、升级与核对二代蓝图
python main.py tmam2 web --decode 蓝图.spz2bp

# Mari 六候选主控模型求值
python main.py tmam2 mari CuCuCuCu

# 重新编译中/英文论文（需 pip install -e ".[docs]"）
python main.py tmam2 paper --all --lang zh
python main.py tmam2 paper --all --lang en
```
