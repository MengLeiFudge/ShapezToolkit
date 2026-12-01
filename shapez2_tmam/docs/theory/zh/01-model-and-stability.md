# TMAM 理论 I：游戏物理规则与求解器底座

**摘要。** 在构造《Shapez 2》通用任意图形制造机（TMAM）时，首要问题在于精确刻画目标全集：在游戏物理规则下究竟哪些图形可以制造、哪些绝对不可制造，从而保证求解器覆盖的集合一个不少、一个不多。若直接从单层原料出发按机器序列正向枚举，状态数会迅速组合爆炸，且搜索树中未出现的图形也无法证明其不可造。本文基于游戏反编译源码（`Game.Content.Features.dll`），严格按非循环依赖顺序推进：先证明改变输入颜色与普通角子类型不改变输出空间结构（标签擦除同态性），把研究合法地降维至四态空间骨架；接着在四态骨架上定位所有加工机器背后唯一的公共重力结算算子 $F$（`ShapeLogic.Collapse`），揭示三条违背直觉的底层机制，并在全部机器语义完备后给出显式的“空间制造路径 $\to$ 带颜色制造路径”提升映射；随后从“为何连逐格落地的 `C–P–C` 都无法制造”出发，导出单列物理壁垒（规则 A）及 $\mathcal{O}(H)$ 状态机；最后探讨在四象限下能否借助**顶针**掏空造出悬空无针环，在“四列圆环融合屏障”处严格证明 $\mathcal{R}(4, H) \subseteq \mathcal{K} \cap \mathcal{A}$。

**关键词：** Shapez 2；TMAM；反编译源码；标签擦除同态；单次结算算子 $F$；支撑图；规则 A；$\mathcal{K}$ 类闭包

## 引言：可制造图形全集的精确刻画

### 研究问题：从正向枚举到结构刻画

要建造覆盖全部可造图形的通用任意图形制造机（TMAM），我们不能停留在“常见结构凭经验拼接”的局部子集上，而必须从根本上确定边界：在游戏底层物理引擎的约束下，所有合法目标图形中究竟哪些属于可制造全集？

### 理论全集 $\mathcal{R}(n, H)$ 的定义与正向枚举的局限

把基准问题写精确并不困难。固定偶数象限数 $n \ge 2$ 与最大层数上限 $H \ge 2$，设 $\mathcal{B}(n)$ 为从矿区直接采集的单层无晶体普通矿形集合，允许使用的机器算子集合 $\mathcal{O}$ 包含**旋转**、**切割**、**交换**、**堆叠**、**顶针**、**结晶**与**染色**。从 $\mathcal{B}(n)$ 出发，经过任意有限次 $\mathcal{O}$ 中操作所能得到的所有非空合法图形，构成**真实可制造图形全集 $\mathcal{R}(n, H)$**（简记为 $\mathcal{R}$）。

但这个生成式定义在研究上几乎没有可操作性：

1. **正向搜索没有停机判据。** 机器步骤每多一层，状态数与加工树便指数膨胀；更致命的是，某个目标在前 10 步未曾出现，我们无法判断它是“第 11 步就能造出”，还是“物理上永远不可制造”。
2. **必须做到“一个不少、一个不多”。** 求解器漏掉哪怕一类边缘合法结构都不完备，而误收哪怕一个不可造图形都会导致构造失败。因此，我们必须从“按操作历史枚举”转向“按图形结构直接给出充要判据”。

### 双集合夹逼路线（$\mathcal{C} = \mathcal{R}$）与验证依据

因此，整个系列采用**双集合夹逼（证明 $\mathcal{C} = \mathcal{R}$）**的研究路线：

```flow
caption: TMAM 理论的总体研究路线：以反编译源码为依据，从构造与不变量两头夹逼确立 C = R
start: 基准全集 R(n, H) | 从单层原料出发，经任意有限次合法机器操作可到达的全部图形
down: 正向穷举无法给出不可造证明，转而剖析游戏底层物理源码
branch:
  step: 方向一：正面构造集 C ⊆ R | 为构造集 C 中每个图形给出合法制造树，保证“一个不多”
  step: 方向二：源码不变量 R ⊆ C | 由底层物理导出局部与全局必要壁垒，保证“一个不少”
endbranch
down: 夹逼闭合两个集合包含关系
ok: 严格等价 C = R | 得到可线性判别、可直接导出制造流程的完备底座
```

验证“一个不多”（$\mathcal{C} \subseteq \mathcal{R}$）只需要给出真能在游戏里跑通的制造步骤；真正卡住所有研究者的，是保证“一个不少”（$\mathcal{R} \subseteq \mathcal{C}$）。仅靠游玩经验归纳规律极易被奇特的多步联动反例击穿，唯一可靠的底座是直接核对游戏本体 `1.2.0-rc3`（Steam build `24668948`）程序集 `Game.Content.Features.dll` 的反编译源码（见[卷 01 来源记录](../../proofs/01-foundations.md#s01-09-h18)）。文中与文末附带的仓库源码文件、行号及参考证明链接，均已在 PDF 中保留为可点击的 GitHub 网页直达链接。

## 图形表示与粘连法则：标签擦除同态与四态空间骨架

### 第一个研究问题：改变输入颜色与角形会不会改变输出空间结构？

展开任何理论推导之前，首先必须排查一个基础降维问题：颜色（8 种）与普通角形状子类型（圆、方、星、风车等）会不会改变机器操作后的空间形态？为了避免把尚未建立完整规则的构造步骤提前扯进来循环论证，这里应当分清先后顺序——在尚未分析完所有机器的构造能力之前，我们首先只检验一件事：**对任意输入修改颜色或普通子类型，是否总保持各机器输出的纯粹空间位置结构不变？**

反编译 `ShapeLogic.cs` 的连接与融合判定以及 `ShapeOperationCrystallize.cs` 的结晶内核，先直接审视底层判定依据：

```csharp
// 源码：ShapeLogic.cs :: Logic_IsConnected & Logic_IsFused (L61–L93)
// 1. 重力粘连：同层左右相邻且均非顶针 'P' 即横粘；仅两颗晶体 'c' 可同列竖粘
if (a.LayerIndex == b.LayerIndex
    && (FastMath.SafeMod(a.PartIndex + 1, partCount) == b.PartIndex
        || FastMath.SafeMod(a.PartIndex - 1, partCount) == b.PartIndex)
    && a.Part.Shape.Code != 'P' && b.Part.Shape.Code != 'P')
    return true;
if (a.Part.Shape.Code == 'c' && b.Part.Shape.Code == 'c'
    && math.abs(a.LayerIndex - b.LayerIndex) == 1)
    return a.PartIndex == b.PartIndex;

// 2. 晶体融合（决定切半/触顶碎裂连锁范围）：仅在两颗相邻晶体 'c' 之间成立
if (a.Part.Shape.Code != 'c' || b.Part.Shape.Code != 'c') return false;
if (a.LayerIndex == b.LayerIndex)
    return FastMath.SafeMod(a.PartIndex + 1, partCount) == b.PartIndex
        || FastMath.SafeMod(a.PartIndex - 1, partCount) == b.PartIndex;
return a.PartIndex == b.PartIndex
    && math.abs(a.LayerIndex - b.LayerIndex) == 1;
```

```csharp
// 源码：ShapeOperationCrystallize.cs :: ExecuteInternal (L34–L47)
for (int i = 0; i < array.Length; i++) {          // 仅遍历当前实际层数内
    ShapeLayer shapeLayer = array[i];
    for (int j = 0; j < input.Shape.PartCount; j++) {
        ref ShapePart reference = ref shapeLayer.Parts[j];
        // 仅改写空格与顶针 P；已有普通角与已有晶体（含其原颜色）原样保留
        if (reference.IsEmpty || reference.Shape.Code == PinShapePart.Code) {
            reference.Shape = CrystalShapePart;
            reference.Color = input.Color;
        }
    }
}
```

### 标签擦除同态性与四态空间全集 $\overline{\mathcal{R}}(n, H)$

引入**标签擦除映射 $\pi$**：将任意带色、带普通子类型的游戏图形，逐格擦除颜色与普通子类型标签，仅保留每个格位在四态字母表 `{., N, C, P}` 中的空间角色（空格、普通角、晶体、顶针），得到对应的**四态空间骨架**。设由擦除后的单层无晶体基础骨架 $\pi(\mathcal{B}(n))$ 出发、在各机器的空间转移算子下生成的全部非空合法空间骨架集合为**空间可制造全集 $\overline{\mathcal{R}}(n, H)$**（简记为 $\overline{\mathcal{R}}$）。基于上述反编译源码，我们可以先不依赖任何复杂构造，直接确立单向的同态投影关系：

**命题 2.1（标签擦除同态性：改变输入颜色与普通子类型不改变输出空间结构）。** 对游戏内的每一种机器算子 $g \in \mathcal{O}$ 及其在四态空间骨架上的对应操作 $\overline{g}$（其中染色操作在 $\pi$ 下等价于恒等映射），只要输入各格保留相同的四态空间角色，便有

$$\pi(g(X_1, \dots, X_r)) = \overline{g}(\pi(X_1), \dots, \pi(X_r)) .$$

特别地，任意带颜色可制造图形的空间骨架必可制造：$\pi(\mathcal{R}(n, H)) \subseteq \overline{\mathcal{R}}(n, H)$。

**证明。** 直接逐项核对 `Game.Content.Features.dll` 中全部算子的 `ExecuteInternal`：首先，`Logic_IsConnected` 与 `Logic_IsFused` 仅读取格位的 `LayerIndex`、`PartIndex` 与 `Code` 是否为 `'P'`/`'c'`，从不读取 `Color` 字段，也不区分圆、方、星、风车等普通形状；其次，结晶只将当前高度内的空格与 `'P'` 写为 `'c'` 并附带输入颜色，保持已有 `'N'` 与 `'c'` 的位置与代码不变；最后，其余结构改造机器及重力结算均只依赖几何分组、融合集合与 `Code`，染色机器仅修改 `Color` 而不改动任何 `Shape` 与空间占位。因此各机器算子与擦除映射 $\pi$ 严格交换，沿任意有限制造树归纳即得 $\pi(\mathcal{R}(n, H)) \subseteq \overline{\mathcal{R}}(n, H)$。证毕。

命题 2.1 允许我们**完全合法地先把颜色与普通形状放在一边，集中把全部机器物理和空间可制造性（$\overline{\mathcal{R}}(n, H)$ 的判定）研究透彻**。至于相反方向——如何把任意一条纯空间骨架的制造路径**严格提升**为一条满足任意指定合法配色的带颜色制造路径——因为需要用到第 3 章完整剖析后的各机器转移语义，我们将在第 3.5 节正面建立这一**路径提升映射**，从而形成逻辑无环的完整等价闭环（完整对照见[卷 01 颜色抽离证明](../../proofs/01-foundations.md#s01-09-h4)）。

### 四态网格与全系列统一读图约定

依据命题 2.1，全系列从此处起先统一在**四态空间骨架**模型下分析机器语义与支撑结构：每个图形表示为层高 `z0..z(H-1)`、象限列 `q0..q(n-1)` 首尾成环的二维网格，每格取值仅限空格（`.`）、普通角（`N`）、晶体（`C`）与顶针（`P`）。同步约定全系列所有配图的统一读图规则（后续各图直接沿用，不再重复附注图例）：

- **顺时针象限编码**：从顶部 12 点方向起顺时针编号 `q0, q1, ..., q(n-1)`；标准四象限下 `q0, q1` 为**右半**，`q2, q3` 为**左半**。
- **来源底色与自动粘连解耦**：格子浅底色只表达来源——**浅蓝**代表单输入或左输入（双输入默认左为下料），**浅橙**代表右输入（上料），**浅绿**代表本步新生成的晶体或顶针；格间的**深灰实心连桥**完全由引擎依据 `Logic_IsConnected` 在每张图上自动计算绘制（包括 `q0 ↔ q(n-1)` 首尾环接短桥）。
- **自上而下正交流程**：机器流程固定自上而下、一行一步用纯正交连线推进（不用箭头）；分叉口固定**左分支画 `切割（取左半）`（留 `q2–q3`）、右分支画 `切割（取右半）`（留 `q0–q1`）**；仅在后文需指名或对照输出时才为图形卡片标注标题。

下图按 [physics.py :: Rules.groups](../../../synthesis/physics.py#L78-L103) 的实现展示引擎自动计算的粘连规则：

```shapegrid
meta: H ≥ 2
caption: Logic_IsConnected 与 Logic_IsFused 决定的三类非空单元自动连桥规则
title: 普通角 N：只横不竖
cols: q0 q1 q2 q3
z1: . N . .
z0: N N . .
note: z0 同层横粘；z1 的 N 不竖粘下方
---
title: 晶体 C：横竖全粘
cols: q0 q1 q2 q3
z1: . C . .
z0: C C . .
note: 同层横粘且上下 C 竖粘成一串
---
title: 顶针 P：绝对孤立
cols: q0 q1 q2 q3
z1: N P N .
z0: P P P .
note: P 与任何上下左右邻居均不产生连桥
```

## 公共重力结算算子 $F$ 与三个反直觉源码机制

### 源码排查结论：哪些机器触发公共重力算子 $F$

研究 TMAM 最省弯路的第一步，就是先查清游戏到底为七种工具写了多少套重力与碎晶规则。直接翻阅所有机器的 `ExecuteInternal` 反编译源码，结论出人意料地干净：**全游戏所有重力掉落、碎晶销毁与层高截断，全部来自同一个公共结算核心 `ShapeLogic.Collapse`**（以下正式记为**单次物理结算算子 $F$**）。

各个加工工具本身并不包含单独的重力算法，它们只是先改写格位，再决定是否把网格交进 $F$：

- **调用 $F$ 的机器**：**切割**（沿中线拆开后对左右两半各自调用 $F$，并传入切割前晶体融合组）、**顶针**（截除上限顶层、整体上移 1 层并在原 `z0` 非空列补入 `P` 后调用 $F$，传入抬升前晶体融合组）、**堆叠**（将上料整体移至高度上限外合并后调用 $F$，不传入融合组），以及**交换**的前半步（内部直接对两路输入分别调用切割）。
- **不调用 $F$ 的机器**：**旋转**、**结晶**、**染色**，以及**交换**的后半步拼合（`MergeHalves`）。

| 工具 | 反编译源码定位与前置改写 | 与算子 $F$ 的配合关系 |
|---|---|---|
| **旋转** | `ShapeOperationRotate`：列索引循环平移 | **不调用 $F$。** 直接折叠输出。 |
| **结晶** | `ShapeOperationCrystallize`：当前高度内空/针填 `C` | **不调用 $F$。** 原图直出，不删不掉。 |
| **交换** | `ShapeOperationSwapHalves`：前半调用两次切割，后半 `MergeHalves` | **前半两次入 $F$；后半拼合不调用 $F$。** |
| **切割** | `ShapeOperationCut`：提取原融合组并沿中线劈成两半 | **左右两半分别入 $F$。** 跨缝晶串随后整组销毁。 |
| **顶针** | `ShapeOperationPushPin`：去顶层、余层加一、原底非空处补 `P` | **补针后入 $F$。** 与顶层融合的晶串随后整组销毁。 |
| **堆叠** | `ShapeOperationStack`：上料统一执行 `LayerIndex += H + 1` | **合图后统一入 $F$。** 不预删上料晶体。 |

由于旋转、结晶以及常规落地的堆叠行为已完全明确，下文不再单列其源码或基础示意图；全系列的流程图则基于 $F$ 统一约定两种紧凑度：**展开式**把触发重力的机器拆成“前置改写”与“$F$”两段独立竖线（即便图形表面不变），不触发 $F$ 的步骤只写操作名；**紧凑式**在后续多步长构造路径中将“机器改写 + $F$”合并记为 `机器 + F`。

### 算子 $F$（`ShapeLogic.Collapse`）的执行逻辑与列顶扫描

既然所有掉落和碎裂归根到底都由同一个函数掌管，理解 TMAM 物理边界的核心就变成一件事：**$F$（`ShapeLogic.Collapse`）内部到底干了什么？** 先看 `ShapeLogic.cs` 中主导逐组阻挡检查、晶体销毁与五阶段流水线的核心代码：

```csharp
// 源码：ShapeLogic.cs :: SimulateFallDownPhysics & Collapse (L384–L438, L530–L548)
// A. 逐组下落判定（仅检查地面与非消失组的正下方直接阻挡）
if (ref2.LayerIndex <= 0) { canFall = false; break; }
if (!Logic_AllowFallDownByOne(ref2, ref3)) { canFall = false; break; }
foreach (ShapePartReference ref4 in group2.References) {
    if (ref4.Part.Shape.DestroyOnFallDown) vanish.Add(ref4);  // 晶体随动销毁
    else keep.Add(ref4);
    ref4.LayerIndex--;
}
groups.Remove(group2);
groups.AddRange(SplitGroupIntoKeepAndVanish(group2, keep, vanish, partCount));

// B. Collapse 五阶段流（BuildGroups 仅开头跑一次，MergeGroups 不重算新接触）
var groups = BuildGroups(list, partCount);
if (fuseGroups != null && fuseGroups.Count > 0)
    ComputeFusingResults(
        ref groups, fuseGroups, list, sourceReferences, partCount
    );
SimulateFallDownPhysics(groups, partCount);
RemoveExcessLayers(groups, maxShapeLayers);        // 截除 LayerIndex >= H
MergeGroups(groups);
var shape = FoldAndConvert(
    GetAllReferences(groups), partCount, shapeIdManager
);
```

把这几段拼在一起，就得到**单次物理结算算子 $F$** 完整精确的五阶段流程：

```flow
caption: 单次物理结算算子 F（ShapeLogic.Collapse）的五阶段执行流
start: 输入待结算网格与可选前置融合集 fuseGroups
down: 第 1 阶段：BuildGroups
step: 按 Logic_IsConnected 一次性划分全部最大粘连组
down: 第 2 阶段：ComputeFusingResults
step: 若某预记录晶体融合组不再完整，整组标为消失（不阻挡也不触发下落）
down: 第 3 阶段：SimulateFallDownPhysics
step: 未被地面或静止组直接挡住的组逐格下落，组内晶体销毁，余下 N/P 刚性整块落稳
down: 第 4 阶段：RemoveExcessLayers
step: 截除层号 >= H 的全部残留格位
down: 第 5 阶段：MergeGroups 与 FoldAndConvert
ok: 原层号折叠输出 | 落稳后新贴在一起的普通角留待下一次操作才重算粘连
```

下图展示一次结算 $F$ 的典型表现：当粘连组因下无阻挡而开始下落时，其中的 `C` 当场销毁，同一组内相连的 `N` 则保持水平刚性连接整体下落（直至某一列先被挡住而全部停稳）：

```shapegrid
width: 245pt
meta: H ≥ 3
caption: 单次结算算子 F：可动组内晶体碎裂，残余 N 保持刚性水平共同下落
cols: q0 q1 q2 q3
z2: . C@1 N@1 N@1
z1: . C@1 .   .
z0: . .   .   N@1
VVV ① 碎晶与刚性下落（F）
cols: q0 q1 q2 q3
z2: . . .   .
z1: . . N@1 N@1
z0: . . .   N@1
```

在编写 Python 求解器时，直接照搬 C# 的逐层循环会极慢；仓库中 [physics.py :: Rules.collapse](../../../synthesis/physics.py#L133-L154) 利用上一步提取的刚性特点做了一次等价简化——先求最大静止集合 `stationary`，余下的可移动格位必定只剩单层 `N` 块或单格 `P`（其中所有晶体早已销毁），因而只需按原层高由低到高做**单遍列顶扫描**：

```python
# 文件：shapez2_tmam/synthesis/physics.py :: Rules.collapse (L133–L154)
vanished = set().union(*(g for g in fused if not g <= cells.keys()))
live = {pos: cell for pos, cell in cells.items() if pos not in vanished}
fixed = (
    self.stationary(live) if any(c[0] == "c" for c in live.values()) else set()
)
result = {pos: live[pos] for pos in fixed}
moving = {pos: c for pos, c in live.items() if pos not in fixed and c[0] != "c"}
barriers, tops = iter(sorted(fixed)), [-1] * self.quadrants
barrier = next(barriers, None)
for block in self.groups(moving):           # moving 仅剩单层 N 块或单格 P
    source = next(iter(block))[0]
    while barrier is not None and barrier[0] < source:
        tops[barrier[1]] = max(tops[barrier[1]], barrier[0])
        barrier = next(barriers, None)
    columns = {q for _, q in block}
    z = 1 + max(tops[q] for q in columns)   # 落在所占列最高障碍正上方一格
    for q in columns:
        tops[q], result[z, q] = z, moving[source, q]
return self.fold(result)                    # 最后截除 z >= height 并折叠
```

这段压缩到十几行的代码不仅把模拟耗时压到线性级别，还顺便把一条极其关键的定理摆在了明面上：在 `Collapse` 中，**凡最终活下来的晶体，在这次结算中一格都没有往下掉过**（掉了一格就必定在 `DestroyOnFallDown` 碎掉了）。

### 源码揭露的三个反直觉机制

通过分析 $F$ 与相关机器源码，我们可以发现三个违背直觉、且直接决定 TMAM 理论边界的底层机制。

#### 机制一：熔合连锁穿透，但交换拼合不重算重力

先看把原图物理撕裂再送进 $F$ 的三处代码：`ShapeOperationCut` 与 `ShapeOperationPushPin` 在破坏结构前先把原晶体融合组记入 `unfold.FusedReferences` 交给 `Collapse`，而 `ShapeOperationSwapHalves` 先用 `CutOperation` 切完四份半形（各自完成 $F$），最后在 `MergeHalves` 里直接把两半拼合后 `FoldAndConvert` 输出——**完全不再调用 $F$**：

```csharp
// 源码：ShapeOperationCut.cs (L37–L43) 与 ShapeOperationPushPin.cs (L34–L46)
// 1. 切割：拆成 q >= cutAt（左半）与 q < cutAt（右半），传入原融合组入 F
var left = unfold.References.Where(r => r.PartIndex >= cutAt).ToList();
var right = unfold.References.Where(r => r.PartIndex < cutAt).ToList();
var leftRes = ShapeLogic.Collapse(
    left, shape.PartCount, MaxShapeLayers,
    ShapeIdManager, unfold.FusedReferences
);

// 2. 顶针：剥离 z = H - 1，余层 +1 并在原底非空处补 P，同样传入原融合组入 F
var keep = unfold.References
    .Where(r => r.LayerIndex < MaxShapeLayers - 1).ToList();
foreach (ShapePartReference item in keep) item.LayerIndex++;
foreach (var r in keep.Where(r => r.LayerIndex == 1))
    buf.Add(new ShapePartReference(
        0, r.PartIndex, new ShapePart(PinShapePart, null)
    ));
var res = ShapeLogic.Collapse(
    buf, input.PartCount, MaxShapeLayers,
    ShapeIdManager, unfold.FusedReferences
);
```

```csharp
// 源码：ShapeOperationSwapHalves.cs :: MergeHalves (L62–L65)
ShapeLogic.UnfoldResult unfoldA = ShapeLogic.Unfold(a.Layers);
ShapeLogic.UnfoldResult unfoldB = ShapeLogic.Unfold(b.Layers);
unfoldA.References.AddRange(unfoldB.References);
return ShapeLogic.FoldAndConvert(
    unfoldA.References, a.PartCount, ShapeIdManager
);
```

因为 `MergeHalves` 拼上的两半各自已经算过一遍 $F$、没有任何悬空未落组件，直接拼合既不可能造出不稳图形，也不会在跨缝处二次触发下落（但下一次再进机器时，跨缝新相邻的格位就会在 `BuildGroups` 中粘成一整组）。这正是为什么我们要把切割、顶针以及交换完整路径单独画出来——下文第 4、5 章全部跨列与跨层壁垒都围绕这三张展开图运作（对应 Python 模型见 [`Rules.cut`](../../../synthesis/physics.py#L163-L169)、[`Rules.pin`](../../../synthesis/physics.py#L177-L185) 与 [`Rules.swap`](../../../synthesis/physics.py#L194-L204)）：

```shapegrid
meta: H ≥ 2
caption: 切割（1 入 2 出，展开式；跨缝融合晶在 F 中整串销毁，随后悬空 N 各自落稳）
cols: q0 q1 q2 q3
z1: N@1 C@1 C@1 N@1
z0: .   N@1 N@1 .
SPLIT 切割（取左半） | 切割（取右半）
cols: q0 q1 q2 q3
z1: .   .   C@1 N@1
z0: .   .   N@1 .
---
cols: q0 q1 q2 q3
z1: N@1 C@1 .   .
z0: .   N@1 .   .
VVV F | F
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: .   .   N@1 N@1
---
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: N@1 N@1 .   .
```

```shapegrid
width: 245pt
meta: H = 3
caption: 顶针（1 入 1 出，展开式；与被截顶层融合的整串 C 在随后的 F 中销毁）
cols: q0 q1 q2 q3
z2: C@1 N@1 .   .
z1: C@1 .   .   .
z0: N@1 N@1 .   .
VVV 顶针
cols: q0 q1 q2 q3
z2: C@1   .     . .
z1: N@1   N@1   . .
z0: P@new P@new . .
VVV F
cols: q0 q1 q2 q3
z2: .     .     . .
z1: N@1   N@1   . .
z0: P@new P@new . .
```

```shapegrid
meta: H ≥ 2
caption: 交换完整路径（2 入 2 出，展开式；各自切半落稳后，拼合不再调用 F）
cols: q0 q1 q2 q3
z1: N@1 N@1 N@1 N@1
z0: N@1 .   .   .
---
cols: q0 q1 q2 q3
z1: .   .   C@2 .
z0: P@2 .   C@2 .
SPLIT 切割（取左半） | 切割（取右半） | 切割（取左半） | 切割（取右半）
cols: q0 q1 q2 q3
z1: .   .   N@1 N@1
z0: .   .   .   .
---
cols: q0 q1 q2 q3
z1: N@1 N@1 .   .
z0: N@1 .   .   .
---
cols: q0 q1 q2 q3
z1: .   .   C@2 .
z0: .   .   C@2 .
---
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: P@2 .   .   .
VVV F | F | F | F
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: .   .   N@1 N@1
---
cols: q0 q1 q2 q3
z1: N@1 N@1 .   .
z0: N@1 .   .   .
---
cols: q0 q1 q2 q3
z1: .   .   C@2 .
z0: .   .   C@2 .
---
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: P@2 .   .   .
XMERGE 拼合 | 拼合
cols: q0 q1 q2 q3
z1: .   .   .   .
z0: P@2 .   N@1 N@1
---
cols: q0 q1 q2 q3
z1: N@1 N@1 C@2 .
z0: N@1 .   C@2 .
```

#### 机制二：局部阻挡不要求落地——支撑图与三类稳态

再回头细看前面 `SimulateFallDownPhysics` 的两行判定代码：`ref2.LayerIndex <= 0` 或 `!Logic_AllowFallDownByOne(ref2, ref3)`。**源码只检查正下方那一格是不是地面或者另一非消失组，压根不关心那条阻挡链最后有没有通到地面！**

换句话说，只要两个（或多个）粘连组在半空中互踩互顶、各自在至少一列被对方卡住正下方，引擎就会判定它们全部 `canFall = false`，于是连带架在它们头上的所有组一起**悬空静止**（[卷 01 第 6.3 节修正记录](../../proofs/01-foundations.md#s01-09-h16)）。

为了精确刻画这一现象，我们定义图形的**支撑图**：以所有最大粘连组为顶点，若组 $u$ 的某格 $(z, q)$ 正下方 $(z - 1, q)$ 属于另一组 $v \neq u$，则画有向边 $u \to v$；含地面 `z0` 格的组为接地终点。一个图形在 $F$ 下静止（$F(X) = X$），当且仅当从每个粘连组出发沿着支撑边要么能走到地面组，要么能走到某个支撑有向环。按这种循环支点是否离不开地面或顶针 `P`，稳定图形严格分为三个互斥阵营：

1. **完全接地类 $\mathcal{G}$**：每个粘连组均能沿向下支撑边到达地面 `z0`（仅以地面为种子即可覆盖全部格位）。
2. **含针稳态环类 $\mathcal{K} \setminus \mathcal{G}$**：存在无法到达地面的粘连组（依附于互锁支撑环），但每个粘连组均能沿支撑边到达地面或至少一枚独立顶针 `P`（即每个无出路末端闭环都包含地面或顶针；将 $\mathcal{G}$ 与 $\mathcal{K} \setminus \mathcal{G}$ 合并记为**稳态可控类 $\mathcal{K}$**）。
3. **悬空无针环类（非 $\mathcal{K}$）**：存在至少一个完全悬空、仅靠 `N` 与 `C` 相互踩压且既不连通地面也不经过任何 `P` 的末端支撑环（部分组无法到达地面或顶针）。

```shapegrid
caption: 按支撑图结构划分的三类稳定图形（全系列在六象限五层首次出现可造的第三类悬空无针环）
title: 1. 完全接地 G
meta: H ≥ 3
cols: q0 q1 q2 q3
z2: N N . .
z1: N . . .
z0: N . . .
note: 逐层向上无环直达地面 z0
---
title: 2. 含针稳态环 K \ G
meta: H = 5
cols: q0 q1 q2 q3
z4: C N . .
z3: C P . .
z2: C N . .
z1: . . . .
z0: N . . .
note: C 形框与 z3-q1 孤立 P 互锁（4q5l 可造）
---
title: 3. 悬空无针环 非 K
meta: n ≥ 6, H = 5
wrap: off
cols: q0 q1 q2
z4: C N N
z3: C . N
z2: C N N
z1: . . .
z0: N . .
note: 省去空列；悬空 C 形框与 z3-q2 孤 N 互卡（6q5l 首次可造）
```

在求解器代码中，判断任意图形是否属于 $\mathcal{G}$ 或 $\mathcal{K}$ 不需要显式建出组图，只需从地面 `z0`（判 $\mathcal{K}$ 时连同全部 `P`）出发做一次线性广度优先洪泛即可（见 [`support.py :: in_support_class`](../../../synthesis/support.py#L8-L30)）。由此还可以立刻得到一条基本稳定性定理，以及一句把 TMAM 难点位置钉死的基础命题：

**定理 3.1（无无针环时一次结算必稳定）。** 若进入 $F$ 前的图形不含纯 `N`/`C` 构成的悬空无针有向环，则一次结算 $F(X)$ 必落入 $\mathcal{K}$（完全无环时落入 $\mathcal{G}$），且满足 $F(F(X)) = F(X)$。

**证明。** 静止粘连组中没有无针环，故静止格沿向下支撑边必达 `z0` 或 `P`。移动组内一切晶体已销毁，余下的单层普通块与单格顶针刚性落下后停在地面或上述静止障碍之上；下一回合重算建组时，同层非针接触只会把非针组并大，既不吞并独立 `P`，也不凭空制造互锁环，故结果稳定于 $\mathcal{K}$（无环时于 $\mathcal{G}$）且二次结算不变。证毕。

**命题 3.2（无晶体图形的可制造性充要条件）。** 不含晶体的合法图形属于 $\mathcal{R}(n, H)$，当且仅当它是稳定的（等价于属于 $\mathcal{G}$）。

**证明。** 无晶体时各粘连组都在同一水平层内，支撑边严格向下无环，稳定性等同于属于 $\mathcal{G}$。因为全过程不会生出晶体，任何产物必落稳在 $\mathcal{G}$；反之对任意无晶体图形 $X \in \mathcal{G}$，从 `z0` 自底向上按同层连通普通块与单格顶针逐块堆叠（顶针单块可先在底层补出所需 `P` 再移入对应层高度），因下方支撑提前就位且同层各块列集不交，每块都会精确卡停在目标高度（见[卷 01 第 3 节](../../proofs/01-foundations.md#s01-09-h7)）。证毕。

由命题 3.2 显然得到：**无晶体图形的可制造性与接地稳定性完全等价，TMAM 的全部深层拓扑困难均源自晶体的参与。由此自然引出一个核心问题：对于上方第 3 类悬空无针环（非 $\mathcal{K}$），引擎物理允许其静止存在，那么我们能否通过机器操作将其制造出来？**

#### 机制三：堆叠上料抬至上限外且不预删晶体——循环上料整块截除

知道了“互锁支撑环在 $F$ 中不动”，再去看一眼 `ShapeOperationStack` 的反编译源码，第三个颠覆常识的漏洞就自己跳出来了：

```csharp
// 源码：ShapeOperationStack.cs :: ExecuteInternal (L36–L45)
var list = ShapeLogic.Unfold(input.LowerShape.Layers).References.ToList();
list.AddRange(
    ShapeLogic.Unfold(input.UpperShape.Layers).References.Select(r => {
        var moved = new ShapePartReference(r);
        moved.LayerIndex += MaxShapeLayers + 1;  // 上料整体移至 H + 1 之外
        return moved;
    })
);
// 不预先删除上料晶体，也不传 fuseGroups；直接并入下料送进 Collapse
return new ShapeStackResult(
    ShapeLogic.Collapse(
        list, input.LowerShape.PartCount, MaxShapeLayers, ShapeIdManager
    )
);
```

直观上容易误以为堆叠会先删除上料晶体再令其余部件下落，实际上源码压根没写“预删上料晶体”这一步（对应 Python 模型见 [`Rules.stack`](../../../synthesis/physics.py#L171-L175)）。之所以常规情形下上料晶体会消失，全靠它在 $z = H + 1$ 失去支撑后顺带在 $F$ 里掉了一格而被销毁！一旦我们拿一个实机可造的 3 层**含针互锁环**（`z0..z2` 构成 `C` 形框与 `z1-q1` 孤立 `P` 互锁）当作右上料（$H = 5$ 时整体被抬到 `z6..z8`，不再接地），真假路径当场分道扬镳（见[卷 01 第 6.2 节](../../proofs/01-foundations.md#s01-09-h15)）：

```shapegrid
width: 330pt
meta: H = 5
caption: 循环上料在堆叠中的源码对照：右输入内部环在 z6..z8 互锁不动，被截高整块切掉
cols: q0 q1 q2 q3
z2: . . .   .
z1: . . .   .
z0: . . N@1 .
---
cols: q0 q1 q2 q3
z2: C@2 N@2 . .
z1: C@2 P@2 . .
z0: C@2 N@2 . .
MERGE 堆叠
cols: q0 q1 q2 q3
z8: C@2 N@2 .   .
z7: C@2 P@2 .   .
z6: C@2 N@2 .   .
z1: .   .   .   .
z0: .   .   N@1 .
SPLIT 真实源码 F（互锁截高） | 误以为先删上料晶再下落
title: 真实游戏输出
cols: q0 q1 q2 q3
z2: . . .   .
z1: . . .   .
z0: . . N@1 .
---
title: 违背源码的伪输出
cols: q0 q1 q2 q3
z2: . N@2 .   .
z1: . P@2 .   .
z0: . N@2 N@1 .
```

**实机验证对照：** 若在游戏内输入下料 `----Cu--` 与上料 `crCu----:crP-----:crCu----`，游戏真实产出仅剩 `----Cu--`。

同时，上例也把“堆叠能不能保留上料晶体”这条路完全堵死了：**无论上料是否含互锁环，上料中的任何晶体都绝不可能活到堆叠输出里**——如果它所在组移动，直接在 `DestroyOnFallDown` 碎裂；如果它靠内部环互锁卡住不动，那就一直留在 `z >= H + 1` 之外被 `RemoveExcessLayers` 整块截除。

### 提炼自源码的六条公理级工具性质

把以上全部反编译结论压成六条可直接在后文用来做证明的不变量（见[卷 01 第 1 节](../../proofs/01-foundations.md#s01-01-h1)）：

1. **列独立与整列置换**：旋转只循环搬移整列；切割与交换只按半幅删选整列，决不把两路输入的同一列按层混搭。
2. **保序垂直下落**：重力仅沿原列竖直下降；同一列内任意两个最终存活单元既不跨列也不互穿上下次序。
3. **非晶单元不被动销毁**：普通角 `N` 与顶针 `P` 永不因下落或碎晶销毁；只要同列更高处仍有晶体保留在上限内，更低的 `N`/`P` 也不可能被顶针截高删掉。
4. **保留晶体的非降性**：所有活到成品里的晶体，自诞生起在 $F$ 中一格都没往下掉过；除了整体被顶针抬高 1 层外，其余任何操作都不改变它的层高。
5. **结晶的无空无针性**：结晶把当前高度内的所有空格与顶针统一改写为晶体，输出内部既没有空格也没有顶针。
6. **堆叠上料无存活晶且不可穿过下料保留晶**：堆叠的上料自上限外落下且自身任何晶体永不存活；若下料某列有晶体活过本次堆叠，上料单元绝不可能穿透该晶体落到它下方。

### 空间路径到带颜色路径的提升映射

截至 3.4 节，我们已经完整查清了全部加工机器与算子 $F$ 在四态空间骨架上的精确规则。现在终于可以无任何前置依赖、无循环论证地补全第 2 章留下的逆向环节：把空间骨架上的构造能力严格提升回带颜色与带普通子类型的游戏全集 $\mathcal{R}(n, H)$。

**定理 3.3（空间制造树到带颜色制造树的路径提升）。** 对任意偶数象限 $n \ge 2$ 与高度上限 $H \ge 2$，给定任意可制造空间骨架 $\overline{X} \in \overline{\mathcal{R}}(n, H)$ 及其一棵空间制造树 $\mathcal{T}$，以及任意对其每个普通单元 `N` 指定合法基础普通形状与合法颜色、对每个晶体单元 `C` 指定合法晶体颜色的带标签目标 $X$（满足 $\pi(X) = \overline{X}$），均可显式构造一棵将 $\mathcal{T}$ 提升为带颜色制造树 $\hat{\mathcal{T}}$ 的映射，使其输出恰为 $X$（[卷 01 颜色抽离证明](../../proofs/01-foundations.md#s01-09-h4)）。

**证明。** 分两步构造提升映射 $\mathcal{T} \mapsto \hat{\mathcal{T}}$：

1. **任意合法配色紧图形的显式无循环构造。** 称高度 $h \le H$ 内全部 $n$ 列全被普通角或晶体占满（无空格与顶针）的带标签图形为紧图形。首先单列构造：固定任意目标列，令其置于 `q0`，而保持其余 $n - 1$ 列在当前层全部用基础普通角填满。从底层 `z0` 逐层向上构建至 `z(h-1)`：当目标格为指定形状与颜色的普通角时，直接堆叠该单层基础普通料（其余列填满普通角，一次落稳）；当目标格为指定合法颜色的晶体时，先将底层或当前已满结构连同该格处的**顶针**备齐（通过与底层基础料配合在目标位置引入 `P` 并保持其余 $n-1$ 列为满高普通柱；由于此前各层全满，全部单元无空洞且逐层接地），再以目标颜色执行**结晶**——由 `ShapeOperationCrystallize.ExecuteInternal` 源码可知，此次结晶仅把刚放入的 `P` 染成目标晶体颜色，丝毫不改动先前任何已有普通角或晶体的配色。$h$ 层造满后，目标列切缝两侧全是普通角、不存在跨切缝融合晶体，因此由第 3 章已确立的**旋转**、**切割**与**交换**语义：我们只需对列索引作递增归并，依次将已合并的连续 $k$ 列与单列构造切出的第 $k + 1$ 列对齐到纯普通列侧切缝并用**交换**（或切割后拼接）合成为满高紧列段；当 $k$ 增至 $n/2$ 时，将前后两份满高且各列全非空的半形通过**交换**的 `MergeHalves` 交叉拼合（不二次结算重力且各列均已满高），即得任意合法配色的紧图形。
2. **沿空间制造树反向赋标签与子树替换。** 取给定空间制造树 $\mathcal{T}$ 的根节点，赋予成品各格目标标签，并从输出向输入逆推：
   - 对**旋转**、**切割**、**交换**、**堆叠**、**顶针**与**染色**节点，每个保留到输出的单元都唯一来自某输入单元（性质 1–4、6），直接把该格的目标标签反向赋给对应输入单元；途中在 $F$ 中碎裂或被切去丢弃的辅助单元可任取合法标签，从而彻底省去末端专门的**染色**工序；若同一中间输出同时供给多个分支但要求不同配色，只需将该分支复制并赋予各自标签即可。
   - 每当逆推遇到**结晶**节点，由性质 5 可知该节点输出必为当前高度内的紧图形（内部无空无针）。此时直接调用第 1 步生成的、带有对应分支所需精确配色的紧图形制造树，整体替换该结晶节点及其原本的前置子树；其余上游分支继续递归逆推至底层基础普通矿形 $\mathcal{B}(n)$。

由于第 1 步替换节点与第 2 步基础供料皆使用真实可执行的带标签操作，且整棵树自底向上每个下游节点仍保持完全相同的空间骨架输入，由命题 2.1 的同态性可知树中后续所有重力下落、熔合销毁、截高与切割结果与原空间制造树 $\mathcal{T}$ 逐格同构，最终精准输出带标签目标 $X$。证毕。

结合命题 2.1 与定理 3.3，空间研究模型与游戏真实解空间之间的桥梁至此完全闭合：

**推论 3.4（空间可造性与带颜色可造性的充要等价）。** 对任意带颜色与普通形状标签的游戏图形 $X$，

$$X \in \mathcal{R}(n, H) \iff \pi(X) \in \overline{\mathcal{R}}(n, H) .$$

因此，只要后续任意一篇论文在四态空间骨架上证明了某个算法所生成的空间集合 $\overline{\mathcal{C}}(n, H) = \overline{\mathcal{R}}(n, H)$（一个不少、一个不多），将其与定理 3.3 的路径提升映射复合，便自动保证了求解器在整个带颜色与多形状解空间 $\mathcal{R}(n, H)$ 上的完备性。

## 从造不出 C–P–C 出发：单列物理壁垒（规则 A）

### 最小撞墙反例：稳稳坐地却不可造的 C–P–C

前面刚用命题 3.2 确认：只要没有晶体，能稳稳站住（$\mathcal{G}$）就能造出来。一旦引入晶体，第一个很自然的试探就是：**是不是只要每个地方都接地稳固、结构看起来清清楚楚，就一定能造？**

拿最简单不过的三层单列图形 `C–P–C`（底 `z0` 为 `C`，中间 `z1` 为 `P`，顶 `z2` 为 `C`）试一下就会立刻撞墙：

```shapegrid
width: 245pt
meta: 任意 n（单列）, H ≥ 3
caption: 稳定却不可制造的最小撞墙反例：单列 C–P–C 逐格坐地（∈ G ⊆ K），但在任何高度与象限数下皆不可造
title: 单列 C–P–C 反例
wrap: off
cols: q0
z2: C
z1: P
z0: C
note: 逐格接地稳固（∈ G），却无法避开结晶改写 P 与顶针仅能补底的冲突
```

试着反推它的最后几步制造方式，马上无路可走：

1. 最上面那颗 `z2` 晶体不可能由堆叠送上（上料晶体必碎或被截），只可能源自同列的一次**结晶**。
2. 但只要在包含下面那颗 `C`（或甚至已有 `P`）的列上做一次**结晶**，当前高度内所有 `P` 都会被原地改成 `C`（性质 5）——也就是说，中间这枚 `P` 绝对不可能比上层那颗 `C` 更早存在！
3. 那能不能先让上下两颗 `C` 生成出来，事后再把这枚 `P` 插到两颗 `C` 中间？还是不行：全游戏唯一能制造新 `P` 的机器只有**顶针**，而顶针永远只在最底层 `z0` 补入新 `P`、把已有结构整体往上抬，根本插不进两颗既有晶体的夹缝里。

这个 `C–P–C` 死结并不是孤例。把单列内部围绕“`P` 到底能从哪来、`C` 下面隔空能有什么”做彻底盘点，就会顺藤摸瓜撞出四条**仅看单个孤立列就能直接判为不可造**的必要条件，统称**规则 A**（全部列合法且底层 `z0` 非空的图形集合记为 $\mathcal{A}$）：

1. **规则 A1（高空顶针下方非空）**：对任意 `z > 0` 的 `P`，其正下方 `(z - 1, q)` 必须非空。
2. **规则 A2（不变量 $Q$：触地针前缀）**：凡离开非针格后才出现的“外侧顶针”（不属于从 `z0` 连续向上的顶针前缀），其上方绝不能再出现晶体 `C`（否则就复现了 `C–P–C` 或“非晶托 `P` 上长 `C`”）。
3. **规则 A3（不变量 $J$：跨空隙晶体下挡须为 `N`）**：对任意 `z > 0` 的晶体 `C`，如果它正下方 `(z - 1, q)` 是空格，那么沿着该列往下碰到的第一个非空格必须是普通角 `N`（因为隔空掉下来或被托住时，下挡若是 `P` 会撞上 A2，若是 `C` 说明曾有相连晶体被从中间劈掉——可竖连晶体本是同一融合组，劈一个就会连坐销毁另一个）。
4. **规则 A4（隔空双晶桥接约束）**：若同列有两颗相继晶体且二者之间夹了至少一个空格，那么两晶之间必须有至少两枚普通角 `N`，并且下方晶体正上方那一格必须非空（因为最后生成上晶的那次结晶瞬间，两晶之间填满无空；之后想在中间掏出空隙而不顺带震碎上晶或下晶，就必须上下各贴一枚不会被销毁的 `N` 把中间可毁晶体隔开）。

```shapegrid
meta: 单列局部条件（任意 n）
caption: 规则 A 排除的四类单列死刑形态（任意一列命中即 ∉ R）
title: A1. 高空坐空针
meta: H ≥ 3
z2: N
z1: P
z0: .
note: z>0 的 P 正下方为空
---
title: A2. 外侧针上长晶
meta: H ≥ 4
z3: C
z2: P
z1: N
z0: N
note: P 离开地针前缀，上方禁出 C
---
title: A3. 跨空晶体踩 P/C
meta: H ≥ 4
z3: C
z2: .
z1: C
z0: N
note: 晶下有空隙时首非空格须是 N
---
title: A4. 双晶缺桥接
meta: H ≥ 4
z3: C
z2: .
z1: N
z0: C
note: 隔空双晶间须 >=2 个 N 且下晶上非空
```

### 制造树归纳证明与单遍状态机实现

上面每一条直观“撞墙理由”，都可以直接用第 3.4 节从源码提炼的六条公理性质写成无懈可击的结构归纳证明（完整细节见[卷 01 第 1 节](../../proofs/01-foundations.md#s01-01) 与[卷 09 来源整理](../../proofs/09-sources.md#s09-02-h1)）：

**定理 4.1（通用单列必要条件 $\mathcal{R}(n, H) \subseteq \mathcal{A}$）。** 对一切偶数象限 $n \ge 2$ 与高度上限 $H \ge 2$，凡属 $\mathcal{R}(n, H)$ 的非空可制造图形，其每一列都严格满足规则 A1–A4。

**证明。** 对制造树自底向上作结构归纳。基础单层普通矿形平凡满足；结晶输出无空无针（性质 5），A1–A4 全部平凡成立；旋转与交换拼合只置换或抽取整列（性质 1），保持单列规则不变。余下在切割、堆叠与顶针后逐条核对保留列：

- **A1（高空针支撑）**：新 `P` 仅由顶针在原 `z0` 非空处生于底层；已有高空 `P` 在落稳时若下方失去阻挡必下落直至停在地面或非空格上（性质 2、3）。
- **A2（不变量 $Q$）**：切割不新增 `P` 且原有 `P` 不能穿过保留晶下落（性质 2、4）；堆叠输出的保留晶只来自下料（性质 6），既保留下料地针前缀，上料 `P` 亦穿不过保留晶；顶针整体抬升 1 层并从新 `z0` 补入连续针位，故地针前缀保持或增长 1，外侧针上方绝不出晶。
- **A3（不变量 $J$）**：考察结算后保留的晶体 $c$。若加工前其正下方紧邻 `C`，二者属同一融合组，删除其一必全删，故 $c$ 存活则下晶亦紧贴存活；若正下方紧邻 `P`，由 $Q$ 知其必属触地针前缀末端，顶针同步抬升补针与切割都不在其间裂空；若正下方已有空隙，由归纳前提其下方首非空格为 `N`，因 `N` 不被销毁且与 $c$ 保序不互穿（性质 2、3、6），该 `N` 仍是最近非空格；若原正下方紧邻 `N`，至多因下方空位下落而拉开间距，下方最近非空格仍为该 `N`。
- **A4（隔空双晶桥接）**：设某列有相继两颗保留晶体 $c_1$（低）与 $c_2$（高）且中间存在空格。由性质 4 与性质 6，沿制造树逆推 $c_2$ 必源自生成它的结晶节点 $op$，且 $c_1$ 在 $op$ 处已处于下方或同批生成。在 $op$ 输出瞬间，由性质 5 知 $c_1$ 与 $c_2$ 之间被 `N` 与 `C` 完全填满、无空无针。此后直至成品，既不能紧贴 $c_1$ 上方放任何后来会被删掉的晶体，也不能紧贴 $c_2$ 下方放后来会被删掉的晶体——否则那些被删晶体就会与 $c_1$ 或 $c_2$ 竖直融合而在销毁时一并毁掉保留晶。因此紧贴 $c_1$ 上方一格在 $op$ 时就必为永久不毁的普通角 $N_1$（性质 3），且没有机器能把 $N_1$ 抬离紧贴 $c_1$ 的位置，故成品中 $c_1$ 上方一格必非空。又因若 $op$ 时两晶之间仅靠唯一一枚 $N_1$ 隔开，两晶高差为 2 且被 $N_1$ 顶死，绝无可能裂出空隙；想在不伤及两颗保留晶的前提下在中段腾出空格，紧贴 $c_2$ 下方在 $op$ 时还必须另有第二枚普通角 $N_2$，成品两晶间至少留存 $N_1, N_2$ 两枚 `N`。证毕。

仓库中 [corners.py :: CornerBuilder.admissible](../../../synthesis/corners.py#L25-L57) 把上述四条看似复杂的历史溯源逻辑，全部压缩成一次从底到顶的 $\mathcal{O}(H)$ 单遍状态机扫查（并在 $H \le 5$ 时进一步预编译为常量位表）：

```python
# 文件：shapez2_tmam/synthesis/corners.py :: CornerBuilder.admissible (L36–L57)
for z, cell in enumerate(cells):
    if cell == PIN:
        if z and cells[z - 1] == EMPTY:       # 违例 A1：高空针正下方为空
            return False
        outside_pin |= not prefix             # 离开地针前缀后出现外侧针
    else:
        prefix = False                        # 遇非 P 格，地针前缀终止
    if cell[0] == "c":
        if outside_pin:                       # 违例 A2（Q）：外侧针上方出晶
            return False
        if z and cells[z - 1] == EMPTY and (
            below in (EMPTY, PIN) or below[0] == "c"
        ):                                    # 违例 A3（J）：跨空隙晶下首格须 N
            return False
        if lower >= 0 and gap and (
            ordinary < 2 or cells[lower + 1] == EMPTY
        ):                                    # 违例 A4：隔空双晶桥接 N 不足
            return False
        lower, ordinary, gap = z, 0, False
    elif cell == EMPTY: gap = True
    elif cell != PIN: ordinary += 1
    if cell != EMPTY: below = cell
return True
```

至此，哪怕在四、六、八或任意偶数象限与任意层数上限下，只要一列违反这套状态机，就能在 $\mathcal{O}(H)$ 时间内直接判为不可造（$\mathcal{R}(n, H) \subseteq \mathcal{A}$）。

## 四象限能否掏出悬空无针环？融合屏障与 $\mathcal{K}$ 类闭包

### 逐个排查工具：只剩“顶针掏空”一条险路

现在终于可以回答第 3.3 节留下的核心问题：**既然游戏源码允许“悬空无针环（非 $\mathcal{K}$）”静止不动，那么在标准四象限（$n = 4$，任意高度上限 $H \ge 2$）下，我们究竟能否造出属于非 $\mathcal{K}$ 的图形？** 自然想到逐一排查全部加工工具，很快可以发现几乎所有通道从一开始就无法穿过：

1. **旋转、结晶与堆叠**：旋转不改变支撑图拓扑；结晶全图无空直连地面；堆叠只是把已经属于 $\mathcal{K}$ 的下料与同样来自 $\mathcal{K}$ 的落定上料叠加（机制三已证实上料哪怕带环也必在上限外被裁光，绝不可能掉进 `z < H` 内成为有效新环），结果相当于在下料支撑图顶部加挂严格向下的无环支链，必然仍属 $\mathcal{K}$。
2. **切割与交换**：标准四象限的半形只有 **2 列**（`q2–q3` 或 `q0–q1`）。在仅 2 列宽的空间里，同一层上最多放 2 个相邻格位；两个互不粘连的非针组绝不可能同时出现在同一层（否则横向直接粘并成同一组），因此各组占用的高度区间互不重叠，支撑边只能严格从高层指向低层、完全成不了环！再看切割与交换：由定理 3.1，进入 $F$ 前的每份 2 列半形里根本没有无针环，所以结算后必全部落入 $\mathcal{K}$；再经 `MergeHalves` 拼合两份属于 $\mathcal{K}$ 的半形后重新合并，各自已有的地面或顶针支撑依然完好，同样生不出跨半形的无针闭环。

排查一圈下来，全游戏唯一还可能搞出事的机器只剩**顶针**。唯一的假想路线是这样的：先造一个还老老实实接地（或靠 `P` 支撑）的四象限图形，里面藏着两三个彼此咬合的半空中组，底下靠一两根带结晶柱的支点接住；然后反复往里面送**顶针**——期待利用顶层触顶引发的整串碎晶反应，沿着一条“暗道”把底下的晶体支点抽空烧断，同时保住上头那几个互相咬合的组不散架，最后刚好剩下一圈**悬空无针环（非 $\mathcal{K}$）**！

### 拓扑铁墙：四列圆环融合屏障引理

动手顺着这条“顶针掏空”路线去构造四象限例子时，却会在圆环几何上撞上一道绝对绕不过去的拓扑铁墙——想要让四列环上几个互不粘连的组在半空中彼此踩压，它们为了在同层互相错开又不粘到一起，必然会在某个中间层把整圈 4 个象限封得密不透风，彻底堵死顶部融晶连锁往下渗透的通路（完整证明见[卷 01 四列环融合屏障](../../proofs/01-foundations.md#s01-05-h3)）：

**引理 5.1（四列圆环融合屏障引理）。** 在 4 列圆环上，若若干互不粘连的非针组构成一个有向支撑环，则其中必有某个组 $G$ 在某一层 $\ell$ 形成**融合屏障**：$G$ 在第 $\ell$ 层至少占 3 格（或占相对两列的 2 颗晶体），包含至少一颗保留晶体，且该层中任何未被 $G$ 占用的空位必与 $G$ 在第 $\ell$ 层的某颗保留晶体水平相邻。

**证明。** 取该支撑环所在强连通分量中最低层号最小的非针组 $G$，选一条由 $G$ 指向分量内另一组 $J$ 的支撑边，设 $G$ 占 $(z, q)$ 而 $J$ 占 $(z - 1, q)$。因 $G$ 的最低层不高于 $J$，$G$ 必同样延伸到第 $z - 1$ 层（或更低）；而在仅有 4 列的圆环上，两个互不粘连的非针组要在第 $z - 1$ 层共存且互不相邻，唯一摆法就是各占 1 格且处于相对两列，故 $G$ 在第 $z - 1$ 层必占对位列 $q + 2$。进而 $J$ 不可能继续伸到第 $z$ 层（否则两个单列组在 $z - 1$ 与 $z$ 层同时卡死在相对列上，不可能让出第 $z$ 层的 $q$ 给 $G$），所以 $G$ 要从第 $z - 1$ 层的 $q + 2$ 爬到第 $z$ 层连接 $(z, q)$，在 $q + 2$ 列从 $z - 1$ 到 $z$ 必是两颗竖直相连的晶体 `C`。现在看第 $z$ 层：$G$ 至少已占 $q$ 与 $q + 2$ 两格；若该层 $G$ 已占到第 3 格，则至多留出 1 个空位，且这个空位在 4 列圆环上两侧都紧贴着 $G$（必紧邻 $(z, q + 2)$ 的晶体），融合屏障当即成立；若第 $z$ 层 $G$ 仍只占 $q$ 与 $q + 2$ 对位两格，则同理第 $z$ 层的 $(z, q)$ 也必是向下不连通其它组的晶体 `C`，且这两列只能继续各自竖直向上长出晶体，直至首次在某层 $\ell$ 占满至少 3 格将两根晶体支路汇合——这一层 $\ell$ 同时继承了两根支路传上来的对位晶体，至多留出的 1 个空位必贴在保留晶体旁，融合屏障仍然必然存在。证毕。

用下面两张 4 列屏障剖面图把逻辑看死：无论落在屏障 1 还是屏障 2，只要未来悬空环里的这组 $G$ 要完整活下来，第 `z2` 层任何没被 $G$ 占用的空位里**绝不可能藏进一颗后来被顶针触顶炸掉的待删晶体**——只要那格敢放待删 `C`，它按圆环邻接就必定与 $G$ 的保留 `C` 融合成一体，触发销毁时必然连带把 $G$ 自己炸碎！于是上方触顶触发的融晶连锁反应无论怎么钻空子，只要碰到第 $\ell$ 层就被彻底焊死，绝无可能穿透下去把下面的支撑销毁掉：

```shapegrid
meta: H ≥ 3
caption: 四列圆环上的两类融合屏障：z2 层任一空位均邻接保留晶体 C，顶部触顶融晶绝不可能向下穿透
title: 屏障 1：同层对位双保留晶
cols: q0 q1 q2 q3
z2: C . C .
z1: N N N N
z0: N . . .
note: q1/q3 若放待删 C 必连带毁掉 q0/q2 保留 C
---
title: 屏障 2：单保留晶连普通横条
cols: q0 q1 q2 q3
z2: C N N .
z1: N N . .
z0: N . . .
note: 唯一空位 q3 按圆环邻接 q0 的 C，融晶无法穿透
```

### 主定理与第二篇衔接

靠引理 5.1 彻底封死“顶针掏空”这最后一条路，任意高度四象限下悬空无针环的不可能性立刻彻底合拢（完整尾端归纳见[卷 01 s01-06](../../proofs/01-foundations.md#s01-06)）：

**定理 5.1（任意高度四象限支撑闭包 $\mathcal{R}(4, H) \subseteq \mathcal{K}$）。** 对任意高度上限 $H \ge 2$，四象限所有可制造图形永远不含悬空无针环，必有 $\mathcal{R}(4, H) \subseteq \mathcal{K}$。

**证明。** 对制造树中的操作节点作结构归纳：单层普通原料与结晶输出显属 $\mathcal{K}$；旋转保持支撑图同构；堆叠在上料不带环或互锁环截高后相当于往下料 $\mathcal{K}$ 支撑图追加向下无环支链，保持 $\mathcal{K}$；切割与交换如 5.1 节所述先将各 2 列半形压回无环再落稳合并，也严格保持 $\mathcal{K}$。

现反证假设制造树上首次出现经过**顶针**从 $\mathcal{K}$ 越界进入非 $\mathcal{K}$ 的输出，其内部存在某悬空无针闭环 $L$。由引理 5.1，$L$ 涉及的非针组里必在某层 $\ell$（取顶针操作前的原坐标，必满足 $\ell \le H - 2$，因原顶层 `H - 1` 已在顶针第一步被剥除）存在一道由组 $G$ 构成的融合屏障。由于第 $\ell$ 层所有未被 $G$ 占用的列都紧邻 $G$ 在该层的保留晶体，顶针由原顶层向下引爆的融合销毁链绝不可能经过第 $\ell$ 层向下穿透（否则必同步销毁 $G$ 自己的保留晶体，与 $G$ 幸存矛盾）。进一步追溯原顶针前输入中承载 $G$ 的半形（或同列低层分支）所依赖的地面或 `P` 支撑链：由于融晶链无法穿透第 $\ell$ 层以下，原先在输入 $\mathcal{K}$ 中把这一屏障整串稳稳托住的接地分支或低层 `P` 支点，以及底端可能新补上的底层 `P`，在本次顶针操作中同样完好无损——这就与输出里的闭环 $L$“既无地面也无顶针支点”矛盾。证毕。

至此，单凭反编译源码与两层拓扑洞察，没有任何暴力搜索，我们就已经在四象限任意高度上牢牢锁死了真实可制造集的外壳：

$$\mathcal{R}(4, H) \subseteq \mathcal{K} \cap \mathcal{A} \quad (\forall H \ge 2)$$

然而这还只是外包边界（跨半形冲突与尾部顶针预算上限尚未计入）。下一篇将转向正面构造 $\mathcal{C}(4, H)$：从 `4q4l` 与罕见 `4q5l` 目录情形出发，最终建立覆盖任意高度的 `Solver4` 与等价定理 $\mathcal{C}(4, H) = \mathcal{R}(4, H)$。

## 文献来源与参考卷索引

| 模块与符号 | 对应本文内容 | GitHub 源码定位 |
|---|---|---|
| `Rules.groups` | 非针横粘与晶体竖直融合逻辑 | [`physics.py` L78–L103](../../../synthesis/physics.py#L78-L103) |
| `Rules.stationary` | 支撑图静止组反向队列求法 | [`physics.py` L105–L131](../../../synthesis/physics.py#L105-L131) |
| `Rules.collapse` | 单次结算算子 $F$ 与列顶扫描 | [`physics.py` L133–L154](../../../synthesis/physics.py#L133-L154) |
| `Rules.cut/stack/pin/swap` | 加工机器物理语义镜像实现 | [`physics.py` L163–L204](../../../synthesis/physics.py#L163-L204) |
| `in_support_class` | 三类稳态（$\mathcal{G}$ 与 $\mathcal{K}$）线性 BFS | [`support.py` L8–L30](../../../synthesis/support.py#L8-L30) |
| `CornerBuilder.admissible` | 规则 A1–A4 的 $\mathcal{O}(H)$ 状态机 | [`corners.py` L25–L57](../../../synthesis/corners.py#L25-L57) |

| 本文范围 | 主题内容 | 完整参考证明卷定位 |
|---|---|---|
| 第 1 章 | 可制造集、夹逼路线与源码版本 | [卷 01 `s01-09-h18`](../../proofs/01-foundations.md#s01-09-h18) |
| 第 2 章 | 粘连/结晶源码与标签擦除同态 | [卷 01 `s01-09-h4`](../../proofs/01-foundations.md#s01-09-h4)、[卷 01 `s01-09`](../../proofs/01-foundations.md#s01-09) |
| 第 3 章 | 算子 $F$、三项机制、公理与路径提升 | [卷 01 `s01-01-h1`](../../proofs/01-foundations.md#s01-01-h1)、[`s01-09-h4`](../../proofs/01-foundations.md#s01-09-h4)、[`s01-09-h15`](../../proofs/01-foundations.md#s01-09-h15)、[`s01-20`](../../proofs/01-foundations.md#s01-20) |
| 第 4 章 | `C–P–C`、规则 A1–A4 与状态机 | [卷 01 `s01-01`](../../proofs/01-foundations.md#s01-01)、[卷 09 `s09-02-h1`](../../proofs/09-sources.md#s09-02-h1) |
| 第 5 章 | 融合屏障引理与 $\mathcal{R}(4, H) \subseteq \mathcal{K}$ 证明 | [卷 01 `s01-05-h3`](../../proofs/01-foundations.md#s01-05-h3)、[`s01-06`](../../proofs/01-foundations.md#s01-06)、[`s01-12`](../../proofs/01-foundations.md#s01-12) |
