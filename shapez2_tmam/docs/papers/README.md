# TMAM 研究汇编

按规格查找判定和实现见[范围导览](../README.md#按范围阅读)。

## 中文七篇融合版（图解与算法系列）

全系列共七篇，中文与英文逐篇对应。每篇配有格网图解、核心源码定位与参考证明索引。

| 篇 | 中文 PDF | 核心主题与主要结果 |
|---|---|---|
| I | [游戏物理规则与求解器底座](zh/TMAM理论I-游戏物理规则与求解器底座.pdf) | 四类网格编码、`collapse` 单次结算、三类支撑拓扑、四条列规则 A 与四象限 $\mathcal{K}$ 类闭包 |
| II | [方形全图形：4分4层、4分5层与任意层](zh/TMAM理论II-方形全图形：4分4层、4分5层与任意层.pdf) | `4q4l` 一次尾针、`4q5l` 两次尾针紧确界，以及无目录逆推全算法 `Solver4` |
| III | [六边形普通模式（6分4层）：三列释放与无目录求解](zh/TMAM理论III-六边形普通模式（6分4层）：三列释放与无目录求解.pdf) | 三列单向剥离、双向失败三条构造与两类禁形、一次尾针紧确界与四列宽度盲区 |
| IV | [六边形五层（6分5层）：悬空无针环与完整判定](zh/TMAM理论IV-六边形五层（6分5层）：悬空无针环与完整判定.pdf) | `6q5l` 首次悬空无针环 $H_3$ / $V_3$、192 个非 $\mathcal{K}$ 骨架、69,744 归一键全闭环与 `FiveLayerHalf` |
| V | [任意象限与任意层总纲：全景地图与通用框架](zh/TMAM理论V-任意象限与任意层总纲：全景地图与通用框架.pdf) | $(n,H)$ 相变表、`10q6l` 半切失稳、奇数不等分、$O(n H)$ 尾部界、`HalfCatalog` 与联合不动点 |
| VI | [任意宽度的深水区：四层条带、五层绕环与六层外柱](zh/TMAM理论VI-任意宽度的深水区：四层条带、五层绕环与六层外柱.pdf) | 四层条带/多轮共支点重切、五层 `12q5l` 绕环与一/两晶预算及三晶界、六层悬浮融合岛与外柱下界 |
| VII | [极限机制与操作下界奇观](zh/TMAM理论VII-极限机制与操作下界奇观.pdf) | 任意轮级联（`18q17l` 算例）、全局强制词 $PS^k$ / $PS^kP$ / $PPP$、四象限交替 8 针界、$4m$ 宽度与 $\alpha$ 容量界 |

## 英文七篇

| Paper | English PDF | Scope |
|---|---|---|
| I | [Model, Invariants, and Stability Boundaries](en/TMAM-Theory-I-Model-Invariants-and-Stability.pdf) | [01-model-and-stability.md](../theory/en/01-model-and-stability.md) |
| II | [Four-Quadrant Synthesis](en/TMAM-Theory-II-Four-Quadrant-Synthesis.pdf) | [02-four-quadrants.md](../theory/en/02-four-quadrants.md) |
| III | [Six-Quadrant Four-Layer Synthesis](en/TMAM-Theory-III-Six-Quadrant-Four-Layer-Synthesis.pdf) | [03-six-quadrants-4l.md](../theory/en/03-six-quadrants-4l.md) |
| IV | [Six-Quadrant Five-Layer Synthesis](en/TMAM-Theory-IV-Six-Quadrant-Five-Layer-Synthesis.pdf) | [04-six-quadrants-5l.md](../theory/en/04-six-quadrants-5l.md) |
| V | [Synthesis at Arbitrary Width and Height](en/TMAM-Theory-V-General-Quadrant-Height-Synthesis.pdf) | [05-general-synthesis.md](../theory/en/05-general-synthesis.md) |
| VI | [Wide Frontiers: Strips, Rings, and Outer Columns](en/TMAM-Theory-VI-Wide-Frontiers-Strips-Rings-and-Outer-Columns.pdf) | [06-wide-frontiers.md](../theory/en/06-wide-frontiers.md) |
| VII | [Cascades and Operation Lower Bounds](en/TMAM-Theory-VII-Cascades-and-Operation-Lower-Bounds.pdf) | [07-cascades-and-bounds.md](../theory/en/07-cascades-and-bounds.md) |

## 编译 PDF

先安装 `pip install -e ".[docs]"`，再从仓库根运行。

```bash
python main.py tmam2 paper --all --lang zh
python main.py tmam2 paper --source shapez2_tmam/docs/theory/zh/01-model-and-stability.md
```

[编译器](build_paper_pdf.py) 将 `theory/zh/`、`theory/en/` 分别编译到 `papers/zh/`、`papers/en/`。`--all --lang all` 生成十四份双语 PDF，`--all --lang zh` 和 `--all --lang en` 各生成七份单语 PDF。单篇可用 `--output` 指定 PDF。双语源码、Markdown 语法、`shapegrid` 图解和版式检查见[论文编写规范](../theory/README.md)。

## 九卷参考证明

参考卷是按主题合并的完整正文。每个原文件的标题、原始路径、SHA-256 和章节锚点都记录在 [sources.json](../proofs/sources.json)；正文中的 `sXX-YY` 锚点用于从旧引用定位到合并卷。

1. [模型、不变量与物理闭包](../proofs/01-foundations.md)
2. [四象限的完整合成与来源判定](../proofs/02-four-quadrants.md)
3. [六象限与一般偶数象限构造](../proofs/03-general-construction.md)
4. [堆叠约化与上料构造](../proofs/04-stacking.md)
5. [重复下落与空间构造](../proofs/05-cascades.md)
6. [全局强制工序与精确下界](../proofs/06-forced-words.md)
7. [顶破约化与候选排除](../proofs/07-reductions.md)
8. [时序电路、程序与实现记录](../proofs/08-circuits.md)
9. [Mari 与外部研究记录](../proofs/09-sources.md)

## 收拢策略

134 篇原专题已合并为 9 卷，Git 历史保留迁移前全文。七篇论文的篇末索引链接到参考卷相应章节。蓝图内的旧 `proof` 字符串作为历史来源标识保留，可由 `sources.json` 解析。

后续完整证明直接维护参考卷；论文正文负责连贯论述，`build_paper_pdf.py` 负责从正文重新编译学术版 PDF（编写规范见 [theory/README.md](../theory/README.md)）。修改结论时同步正文和对应参考卷，不再恢复零散专题副本。

## 证据边界

可制作性结论来自人工证明。参考卷另记录局部物理复演与构造枚举，包含近期级联、宽半切、三列半形及尾针改写。静态报告提供网表规模。具体游戏存档的运行验收仍待完成。
