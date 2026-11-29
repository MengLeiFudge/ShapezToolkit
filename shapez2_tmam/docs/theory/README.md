# TMAM 理论论文源码与编写规范

中英文各八篇，分别位于 `zh/` 和 `en/`，文件名逐篇对应。正文的编号、符号和参考卷锚点须在双语间一一对应。PDF 见[论文目录](../papers/README.md)。

## 八篇论文

| 篇 | 中文源码 | English source | 范围 |
|---|---|---|---|
| I | [模型、不变量与稳定性分界](zh/01-model-and-stability.md) | [Model, Invariants, and Stability Boundaries](en/01-model-and-stability.md) | 单次结算、列内不变量、尾部长度和全宽高的整图及半切分界 |
| II | [四象限合成：四层、五层与任意高度](zh/02-four-quadrants.md) | [Four-Quadrant Synthesis](en/02-four-quadrants.md) | `4q4l`、`4q5l` 和任意共同高度的无目录逆推 |
| III | [六象限四层的无目录完整合成](zh/03-six-quadrants-4l.md) | [Six-Quadrant Four-Layer Synthesis](en/03-six-quadrants-4l.md) | 三列释放、局部半形充要判据、一次尾针紧确界与四列障碍 |
| IV | [六象限五层的结构压缩与完整判定](zh/04-six-quadrants-5l.md) | [Six-Quadrant Five-Layer Synthesis](en/04-six-quadrants-5l.md) | 192 个带方向骨架、堆叠约化、69,744 个归一半形的完整判定与两针界 |
| V | [任意象限与任意高度的分层合成](zh/05-general-synthesis.md) | [Synthesis at Arbitrary Width and Height](en/05-general-synthesis.md) | 原位不等分、四层条带、真实半形与上料摘要联合闭包 |
| VI | [重复下落级联与全局强制工序](zh/06-cascades-and-forced-words.md) | [Cascades and Forced Operation Words](en/06-cascades-and-forced-words.md) | 六象限任意轮级联、最小偶数宽度与强制工序 |
| VII | [交替重排、正规形与多窗口参数族](zh/07-alternating-reductions.md) | [Alternating Reductions and Multiwindow Families](en/07-alternating-reductions.md) | 跨 $L$ 改写、完全交替上界、窗口族与并行供料排程 |
| VIII | [落地记录与空间容量下界](zh/08-landing-and-capacity-bounds.md) | [Landing Records and Capacity Bounds](en/08-landing-and-capacity-bounds.md) | 最浅来源、逐层独立集、跨层割集与错层宽度界 |

后篇引用前篇的定理。正文通过 `../../proofs/卷名.md#sXX-YY` 链接到[参考证明](../proofs/README.md)，PDF 保留参考卷索引。四、六象限的五层尾针紧确界分别见第二、四篇。四层混合条带的开放边界见第五篇。

## 论文 Markdown 编写与 PDF 编译规范

[排版脚本](../papers/build_paper_pdf.py) 将 Markdown 转为 Typst，再生成 A4 单栏 PDF。中文正文用宋体，标题用黑体，定理陈述用楷体。英文正文用 New Computer Modern，定理陈述为斜体，节首后的段落首行缩进 `1.5em`。数学用 New Computer Modern Math。

### 1. 篇首版头与章节层级

篇首先写顶层标题，再写摘要和关键词。编译器用这些字段生成居中版头与摘要区。

```markdown
# TMAM 理论 VII：论文主标题

**摘要。** 在此编写单段连贯摘要，概括研究模型、核心定理与适用边界……

**关键词：** 关键词一；关键词二；关键词三；关键词四

## 1. 第一节标题

### 1.1 第一小节标题
```

标题逐级使用 `##`、`###`、`####`。编译时去掉手写编号，由 Typst 统一连续编号。英文用 `**Abstract.**` 和 `**Keywords:**`，节号与中文保持一致。

末节使用 `## 文献来源与参考卷索引`，英文用 `## References and Proof Volume Index`。两种语言的索引节均无编号，表格逐行对应正文范围和完整证明。

### 2. 定理、定义与证明环境

定理与定义在段首用粗体标签，按所属一级节编号。

| 环境 | 中文标签 | 英文标签 |
|---|---|---|
| 定理 | 定理、引理、命题、推论、猜想 | `Theorem`、`Lemma`、`Proposition`、`Corollary`、`Conjecture` |
| 定义 | 定义、公理、性质、反例、例、注记、注、约定 | `Definition`、`Axiom`、`Property`、`Counterexample`、`Example`、`Remark`、`Note`、`Convention` |
| 证明 | 证明、构造与证明、制造凭据 | `Proof`、`Construction and Proof`、`Manufacturing Certificate` |

例如 `**定理 2.1（名称）。**` 对应 `**Theorem 2.1 (Name).**`。证明可包含多个段落、行间公式、列表与表格，以 `证毕。`、`Q.E.D.`、`This completes the proof.`、`$\square$` 或 `□` 结束。编译时右对齐输出统一的 `□`。跨节长证明可在最后一小节用 `定理 X.Y 得证。` 收尾。

### 3. 数学公式支持范围与三条硬性禁忌

行内公式写为 `$...$`，行间公式用独立行的 `$$` 包围。中文排版会补齐汉字与行内公式间距，英文沿用原稿空格。内置转译器支持以下常见 LaTeX 语法。

- **结构与定界**：上下标 `x_i, x_{i+1}, h_D(q)`、分式 `\frac{a}{b}`、根号 `\sqrt{x}`、取整 `\lfloor x \rfloor` / `\lceil x \rceil`、花括号集合 `\{ q \in \mathbb{Z}_n \mid r_q \ge p \}`（空集统一写 `\varnothing`）、分段函数 `\begin{cases} a, & x > 0, \\ b, & x \le 0. \end{cases}`；
- **字体与算子**：花体 `\mathcal{Q}, \mathcal{J}, \mathcal{K}, \mathcal{R}`，黑板粗体 `\mathbb{Z}, \mathbb{N}`，正体算子 `\mathrm{Cut}, \operatorname{Swap}, \max, \min, \gcd`（`cap` 建议写 `\operatorname{cap}`），公式内中文短说明 `\text{且 }`；
- **符号与多字母序列**：`\le, \ge, \neq, \equiv, \approx, \sim, \in, \notin, \subseteq, \supseteq, \subset, \supset, \cup, \cap, \setminus, \times, \cdot, \to, \mapsto, \implies, \iff, \forall, \exists, \dots, \cdots`；形如 `$PS^kPP$`、`$DDD$`、`$CC$` 的多字母大写序列会自动拆分为单字母数学变量并置，不会触发 Typst 未知多字母变量报错。

编写数学式时须严格遵守**三条禁忌**：

1. **禁止在 `$...$`（含 `\text{...}`）内部嵌套反引号 `` `...` ``**：Typst 数学模式不接受内联 raw 标记；短代码如 `` `SuSu----` `` 请置于公式外的正文或代码块中。
2. **禁止用 ` ```text ` 代码块代替数学公式**：所有等式、不等式与推导链一律使用 `$$ ... $$`；` ```text ` 代码框仅用于二维格位矩阵（`z / q0 q1 ...`）和游戏形状短代码。
3. **禁止在普通正文中使用未配对的裸 `$`**：如需书写字面美元符号请转义或改用文字表述，避免整段误入数学模式。

### 4. 学术三线表与防断页控制

- 标准 Markdown 表格自动编译为无竖线学术三线表（顶底线 `1.0pt`、表头分隔线 `0.5pt`）。表格切分器已识别数学模式与行内代码，单元格内可直接书写 `$|G(B)|$` 或 `$I \cap J \neq \varnothing$` 而无需转义竖线。
- **自动防断页**：总行数 `<= 9` 行（含表头）的紧凑三线表，以及行数 `<= 22` 行的 ` ```text ` 格位/短代码框，默认设置 `breakable: false` 保持整块同页；超出阈值的长表或跨层大网格自动允许跨页续排。

### 5. 编译命令与质检流程

在仓库根目录运行以下命令。

```powershell
.\.venv\Scripts\python.exe main.py tmam2 paper --all --lang all
.\.venv\Scripts\python.exe main.py tmam2 paper --source shapez2_tmam/docs/theory/en/07-alternating-reductions.md
```

`--all --lang all` 编译中英 16 份 PDF，省略 `--lang` 时默认为 `all`。用 `--lang zh` 或 `--lang en` 只编译一组。单篇默认从源码目录识别语言，也可显式传入 `--lang`。文件和标题对应关系由编译器的 `PAPER_TITLES` 注册。

`typst.compile_with_warnings` 返回警告时保留该篇原 PDF。版式改动后，用 `typst.compile(..., format="png", ppi=144.0)` 渲染并检查首页、定理字形、公式、三线表和证毕符。编号、范围或标题变化后同步更新[论文目录](../papers/README.md)和对应参考卷的引用，保留已有 `sXX-YY` 锚点。
