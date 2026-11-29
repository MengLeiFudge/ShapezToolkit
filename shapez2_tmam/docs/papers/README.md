# TMAM 研究汇编

按规格查找判定和实现见[范围导览](../README.md#按范围阅读)。

## 双语论文

| 篇 | 中文 PDF | English PDF | 主要结果 |
|---|---|---|---|
| I | [模型、不变量与稳定性分界](zh/TMAM理论I-模型、不变量与稳定性分界.pdf) | [Model, Invariants, and Stability Boundaries](en/TMAM-Theory-I-Model-Invariants-and-Stability.pdf) | 列内不变量、单次结算、宽高支撑闭包和真实半切稳定性 |
| II | [四象限合成：四层、五层与任意高度](zh/TMAM理论II-四象限合成：四层、五层与任意高度.pdf) | [Four-Quadrant Synthesis](en/TMAM-Theory-II-Four-Quadrant-Synthesis.pdf) | 四层与五层的局部半形、一次与两次尾针紧确界、任意高度逆推 |
| III | [六象限四层的无目录完整合成](zh/TMAM理论III-六象限四层的无目录完整合成.pdf) | [Six-Quadrant Four-Layer Synthesis](en/TMAM-Theory-III-Six-Quadrant-Four-Layer-Synthesis.pdf) | 三列半形的三个构造与两类禁形、一次尾针紧确界、四列障碍 |
| IV | [六象限五层的结构压缩与完整判定](zh/TMAM理论IV-六象限五层的结构压缩与完整判定.pdf) | [Six-Quadrant Five-Layer Synthesis](en/TMAM-Theory-IV-Six-Quadrant-Five-Layer-Synthesis.pdf) | 192 个非 $\mathcal{K}$ 骨架、堆叠约化、69,744 个归一半形零残余与两针界 |
| V | [任意象限与任意高度的分层合成](zh/TMAM理论V-任意象限与任意高度的分层合成.pdf) | [Synthesis at Arbitrary Width and Height](en/TMAM-Theory-V-General-Quadrant-Height-Synthesis.pdf) | 奇数不等分、四层双排混合条带及有限状态尾部、五层一次重结算与顶针阈值、切前等价及外柱制造 |
| VI | [重复下落级联与全局强制工序](zh/TMAM理论VI-重复下落级联与全局强制工序.pdf) | [Cascades and Forced Operation Words](en/TMAM-Theory-VI-Cascades-and-Forced-Words.pdf) | 六象限的任意轮级联及最小偶数宽度，强制词 $PS^k$、$PS^kP$、$PPP$ |
| VII | [交替重排、正规形与多窗口参数族](zh/TMAM理论VII-交替重排、正规形与多窗口参数族.pdf) | [Alternating Reductions and Multiwindow Families](en/TMAM-Theory-VII-Alternating-Reductions-and-Windows.pdf) | 等长改写、完全交替八针上界、窗口谱与并行供料 |
| VIII | [落地记录与空间容量下界](zh/TMAM理论VIII-落地记录与空间容量下界.pdf) | [Landing Records and Capacity Bounds](en/TMAM-Theory-VIII-Landing-Records-and-Capacity-Bounds.pdf) | 最浅来源的 $4m$ 界、底针切向、逐层独立集及错层宽度界 |

## 编译 PDF

先安装 `pip install -e ".[docs]"`，再从仓库根运行。

```bash
python main.py tmam2 paper --all --lang all
python main.py tmam2 paper --source shapez2_tmam/docs/theory/en/02-four-quadrants.md
```

[编译器](build_paper_pdf.py) 将 `theory/zh/`、`theory/en/` 分别编译到 `papers/zh/`、`papers/en/`。全量编译生成 16 份 PDF。用 `--all --lang zh` 或 `--all --lang en` 可单独编译一组。单篇可用 `--output` 指定 PDF。双语源码、Markdown 语法和版式检查见[论文编写规范](../theory/README.md)。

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

134 篇原专题已合并为 9 卷，Git 历史保留迁移前全文。八篇论文的篇末索引链接到参考卷相应章节。蓝图内的旧 `proof` 字符串作为历史来源标识保留，可由 `sources.json` 解析。

后续完整证明直接维护参考卷；论文正文负责连贯论述，`build_paper_pdf.py` 负责从正文重新编译学术版 PDF（编写规范见 [theory/README.md](../theory/README.md)）。修改结论时同步正文和对应参考卷，不再恢复零散专题副本。

## 证据边界

可制作性结论来自人工证明。参考卷另记录局部物理复演与构造枚举，包含近期级联、宽半切、三列半形及尾针改写。静态报告提供网表规模。具体游戏存档的运行验收仍待完成。
