# TMAM 理论论文源码与编写规范

中文版现为**七篇融合版**（`zh/`，以游戏直觉、`shapegrid` 彩色图解和精简 Python 代码为主轴）；英文版仍保留既有的八篇结构（`en/`），待中文七篇定稿后再行对齐。PDF 见[论文目录](../papers/README.md)。

## 中文七篇融合版源码

| 篇 | 中文源码 | 范围 |
|---|---|---|
| I | [游戏物理规则与求解器底座](zh/01-model-and-stability.md) | 网格四角色、单次结算 $F$、三类拓扑、规则 A 与四象限 $\mathcal{K}$ 闭包 |
| II | [方形全图形：4分4层、4分5层与任意层](zh/02-four-quadrants.md) | `4q4l`、`4q5l` 与任意共同高度无目录逆推全算法 `Solver4` |
| III | [六边形普通模式（6分4层）：三列释放与无目录求解](zh/03-six-quadrants-4l.md) | 三列剥离、双向失败三条构造/两类禁形、一次尾针紧确界与四列盲区 |
| IV | [六边形五层（6分5层）：悬空无针环与完整判定](zh/04-six-quadrants-5l.md) | 悬空无针环 $H_3/V_3$、192 个非 $\mathcal{K}$ 骨架、69,744 归一键全闭环与 `FiveLayerHalf` |
| V | [任意象限与任意层总纲：全景地图与通用框架](zh/05-general-synthesis.md) | $(n,H)$ 相变地图、`10q6l` 半切失稳、奇数不等分、$O(n H)$ 尾部界与 `HalfCatalog` |
| VI | [任意宽度的深水区：四层条带、五层绕环与六层外柱](zh/06-wide-frontiers.md) | 四层条带/多轮共支点重切、五层 `12q5l` 绕环与一/两晶预算及三晶界、六层外柱下界 |
| VII | [极限机制与操作下界奇观](zh/07-cascades-and-bounds.md) | 任意轮级联（`18q17l`）、全局强制词、四象限交替 8 针界与 $4m / \alpha$ 容量下界 |

正文通过 `../../proofs/卷名.md#sXX-YY` 链接到[参考证明](../proofs/README.md)，PDF 保留参考卷索引。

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

`--all --lang zh` 编译当前中文 7 篇融合版 PDF；`--all --lang en` 编译既有 8 篇英文版。单篇默认从源码目录识别语言，也可显式传入 `--lang`。文件和标题对应关系由编译器的 `ZH_PAPER_TITLES` 与 `EN_PAPER_TITLES` 注册。

`typst.compile_with_warnings` 返回警告时保留该篇原 PDF。版式改动后，用 `typst.compile(..., format="png", ppi=144.0)` 渲染并检查首页、图解格网、代码块、公式、三线表和证毕符。编号、范围或标题变化后同步更新[论文目录](../papers/README.md)和对应参考卷的引用，保留已有 `sXX-YY` 锚点。

### 6. 彩色图解（`shapegrid`）、流程图（`flow`）与 Python 代码卡约定

- **彩色向量格网 ```` ```shapegrid ````**：用 `z0, z1, ...`（自顶向下书写，底为 `z0`）列出各行格位：`N` 普通角、`M` 异组角、`C` 晶体、`P` 针、`×` 碎晶、`·` 空格、`!` 后缀红框高亮、`---` 分隔面板、`===> 说明` 插入过渡箭头、`cols: ... | ...` 指定切缝与列头，可选 `badge: ok/fail/warn/info 标签` 徽章。多步面板按 `425pt` 行宽自动换行且单排水平垂直居中。
- **发现路线与决策流程图 ```` ```flow ````**：支持 `start:`、`step:`、`check:`、`ok:`、`fail:` 节点（`标题 | 说明`）、`down: 标签` 垂直箭头与 `branch: ... endbranch` 多列并排分支框。
- **Python 源码对照卡 ```` ```python ````**：首行写 `# 文件：shapez2_tmam/synthesis/...` 生成带文件路径顶栏的高亮代码卡，内部须带清晰中文行内注释，每行建议不超过 `78` 字符以免 PDF 折行。
