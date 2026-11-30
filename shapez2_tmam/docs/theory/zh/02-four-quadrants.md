# TMAM 理论 II：方形全图形：4 分 4 层、4 分 5 层与任意层

**摘要。** 本文完整解决最经典的四象限（方形）图形的逆向判定与配方生成，覆盖普通难度（$H=4$）、疯狂难度（$H=5$）以及任意共同高度上限 $H\ge2$。核心算法采用“局部半形规则 + 无目录逆推”，彻底省去上万条预存半形查表目录：任何可制造目标，先在最后一步沿着 `Stack` 和至多少数几次 `Pin` 逆推，再把余下底座按一条切线拆成两份独立的两列半形拼出。我们同时给出了尾部最少顶针次数的紧确界：$H=4$ 至多需要 $1$ 次，$H=5$ 至多需要 $2$ 次，且存在明确的反例证明两档紧确上界都不能再压低。

**关键词：** 四象限；`4q4l`；`4q5l`；无目录逆推；两列半形；最少尾针数

## 1. 求解策略总览：先逆推尾巴，再做两半边

> **游戏直觉：** 造一个复杂的方形图形，最怕最后一步还得用各种诡异半形去凑。求解器的秘诀恰好相反——把最后几步**顶针 + 普通堆叠**从结果身上剥掉，剩下的半边往往简单得就像两根柱子！

因为第一篇已经证明四象限永远属于稳态类 $\mathcal{K}$，任意合法的末端堆叠都可以无损压成“标准普通/针单层上料”，而最后一个切/换（`Cut` / `Swap`）之后，整个尾部永远可以化简成“**两半交换起点 $\to$ 少数几次 `Pin` 与逐层 `Stack` 混合交替 $\to$ 目标**”。

整个 `Solver4` 的求解过程如一条清晰的双端收敛流程：

| 模型规格 | 两列半形判定法 | 尾部最少顶针紧确上界 | 目标源码模块 |
|---|---|---|---|
| `4q4l`（普通模式） | 单查列规则 A + 稳定性 | 恰为 **$1$** 次（已证紧确） | `corners.py`、`solver4.py` |
| `4q5l`（疯狂模式） | 四类构造覆盖全体两列半形 | 恰为 **$2$** 次（已证紧确，存在必用 $2$ 针见证） | `corners.py`、`solver4.py`、`pin_patterns.py` |
| `4qHl`（任意高度 $H\ge2$） | 带柱列构造（不查全表目录） | 随最低可保晶层上界收敛 | `solver4.py`、`inverse.py` |

## 2. 4 分 4 层：两列直判与 1 次尾针封顶

> **游戏直觉：** 四层高的方形零件高度实在有限，两列小半块里面根本塞不下需要“先搭空中晶体再删底”的拐弯花样。只要每列自己合法、整体能稳住，就一定能直接用角柱和脚手架搭出来。

### 2.1 两列半形的充要条件（不用大字典！）

在 `4q4l` 里，旋转归一化后只看前两列 $q_0, q_1$ 构成的半形，其可制造性与“每列满足规则 A + 整半稳定”完全等价：

```python
# 文件：shapez2_tmam/synthesis/corners.py
def accepts_half(self, target: Shape) -> bool:
    """检查 q0/q1 两列的 A 条件与稳定性；循环支撑也算直接阻挡。"""
    if any(cell != EMPTY for row in target.layers for cell in row[2:]):
        raise ValueError("两列判据只接受 q0/q1；其他方向先旋转")
    for q in (0, 1):
        if not self.admissible(tuple(row[q] for row in target.layers)):
            return False
    return self.stable_half(tuple(row[:2] for row in target.layers))
```

### 2.2 为什么 `4q4l` 尾部至多只需要 1 次顶针？

**定理 2.1（`4q4l` 的 1 次尾针紧确界）。** 任意合法的 `4q4l` 目标，总存在一段尾部最多使用 **$1$** 次 `Pin` 的完整制造配方；且该上界是紧确的（存在目标从任何合法交换起点出发都需要至少 $1$ 次尾针）。

为什么一次就够？原因直观得令人惊讶：如果在四层高度内执行了两次以上 `Pin`，目标最深的那颗晶体最初顶多坐在 `z1` 或 `z0`；而两列半形早就自由支持底层直接起针或直接保晶，凡是需要两次抬升的深晶，在切前准备阶段就能事先用“低一层直接建好 + 上层普通角压住”，省去第二次尾部抬升。

另一方面，确实存在必须靠最后那 $1$ 次 `Pin` 才行得通的四层目标——例如下图的典型跨半针撑门拱：

```shapegrid
caption: 四层恰需 1 次尾针的代表目标（切开后两半交界处的低晶必须在最后一刻才被顶上来并同步补出四针基座）
title: 1 次尾针前置起点 B
cols: q0 q1 | q2 q3
z3: .  .  | .  .
z2: N  N  | N  N
z1: N  C  | N  .
z0: C  N  | .  N
===> 最后一次 Pin + 补帽
title: 目标（唯一合法尾部需至少 1 次 Pin）
cols: q0 q1 | q2 q3
z3: N  N  | N  N
z2: N  C  | N  .
z1: C  N  | .  N
z0: P  P  | P  P
note: 两半交换无法跳过末尾集体抬升
```

## 3. 4 分 5 层（疯狂模式）：4 类本地模板与 2 次尾针界

> **游戏直觉：** 多出一层（共 $5$ 层）之后，单个 $2$ 列小半边里总算放得下“一格悬空晶体被顶针和横条护送上升”的小把戏了；好在变化仍然很少，用四把现成的刷子就能把两列半形彻底刷干净。

在 `4q5l` 中，不再只是验证稳定就完事，还需要给出真实可执行的构造方案。研究证明，所有合法的 `4q5l` 两列半形都可以由以下四种基础模式组合制造（见 `corners.py` 与 [卷 02 `s02-03`](../../proofs/02-four-quadrants.md#s02-03)）：

1. **规则单列 / 双柱直建**：各列满足独立构造条件，分别做完再同组或交替堆入。
2. **底端垫晶接力（第 `z1–z2` 层转交）**：利用相邻列的低普通格作为支撑，让带晶柱顺利越过空隙。
3. **带外柱脚手架**：借助邻近废弃列暂时撑住中间层，再一刀切掉废弃列并保证主列留在正确位置。
4. **顶部安全封盖追加**：通过先把基础体降一格建好，再在顶端追加带保护晶体的标准上料。

在尾部顶针次数方面，以前最保守的理论估计在五层高度可能需要 $3$ 次尾针；经过逐层消去顶盖和低部来源等价改写，我们把上界严格压低到了至多 **$2$** 次——并且找到了必须用足 $2$ 次尾针的反例见证，因此 `2` 是 `4q5l` 的**紧确界**（同时实证排除了 `4,004` 个双针来源里的 `137` 个零针假阳性并全部归入一针配方）。

**定理 2.2（`4q5l` 尾针紧确上界降至 2 次）。** 任意合法的 `4q5l` 目标，均存在一种尾针次数不超过 $2$ 次的合法制造配方；当且仅当第 $4$ 层含保留晶体时尾部可能需要用到 $2$ 次 `Pin`，不存在必须 $3$ 次尾针的 `4q5l` 目标。

```shapegrid
caption: 在 4q5l 中通过顶盖替换压减第三次 Pin 的直观对比：原本在 z4 需删顶晶再降格，可直接把准备阶段的晶帽换成普通角并保住 z0 地基
title: 三针冗长思路（旧）
cols: q0 q1 | q2 q3
z4: C! .  | .  .
z3: N  N  | N  N
z2: .  C  | .  .
z1: N  N  | N  N
z0: P  P  | P  P
===> 顶盖换为普通角并少顶一次
title: 两针以内的直接起点
cols: q0 q1 | q2 q3
z4: N  .  | .  .
z3: .  C  | .  .
z2: N  N  | N  N
z1: P  P  | P  P
z0: N  N  | .  .
note: z0 保留稳定地基，至多两次 Pin 到达同一目标
```

## 4. 任意高度 4qHl：无目录逆推全算法 `Solver4`

> **游戏直觉：** 当高度不再局限在 $4$ 或 $5$，而是升到 $8$ 层、$12$ 层甚至更高时，绝对不能提前算一张覆盖全部半形的查询表（表会天文数字般膨胀）。`Solver4` 直接做“倒推剥洋葱”：从目标出发尝试直拆两半；拆不动，就向上反推一层 `Stack` 或逆解一次 `Pin`，直到退回能拆成两半为止！

`Solver4` 是整个四象限通用层高引擎的核心实现（已完整实测覆盖 $H=2$ 直至 $18$ 层的大量两列和全图目标）。它的核心调度 `solve(target)` 与直拆 `_start(target)` 直接摘自仓库源码：

```python
# 文件：shapez2_tmam/synthesis/solver4.py
class Solver4:
    def solve(self, target: Shape) -> Result:
        """返回合法制造树或穷尽后的不可制作。"""
        self.constructor.halves.clear()
        if (rejected := self.constructor.check_target(target)) is not None:
            return rejected
        if not in_support_class(self.rules, target):
            return Result("unsolvable", None, "四象限可制作图形须在 K 类")
        clayers = [
            z for z, r in enumerate(target.layers)
            if any(c[0] == "c" for c in r)
        ]
        pin_bound = min(clayers[0], max(0, clayers[-1] - 1)) if clayers else 0
        if self.rules.height in (4, 5):
            pin_bound = min(pin_bound, 2 if 4 in clayers else 1)
        recipe = self._tail(target, remaining_pins=pin_bound)
        if recipe is not None:
            return Result("solved", recipe, "统一双半形与有界尾部")
        return Result("unsolvable", None, "已穷尽局部起点及有界尾部")

    def _start(self, target: Shape) -> Recipe | None:
        tall = self.rules.height > 5
        for prefix in (self.predecessors(target) if tall else (target,)):
            for start in range(2):
                src = prefix if tall else minimal_start(
                    self.rules, target, start
                )
                if src is not None:
                    found = self.constructor.paired_halves(src, start)
                    if found is not None:
                        return self._finish(found, target)
        return None
```

而当 `_start(target)` 发现目标还带有跨半互锁、必须经过尾部 `Pin` 时，`_tail` 会先调用 `stack_predecessors`（五层下配合 `pin_prefix_limits` 剪枝），再交给按**固定顶层晶体掩码与下方柱高**分类的 `pin_families`（或一般层数的 `pin_predecessors`）逐层回溯：

```python
# 文件：shapez2_tmam/synthesis/solver4.py
    def _tail(
        self, target: Shape, *,
        skip_start: bool = False, remaining_pins: int = 3
    ):
        if not skip_start and (found := self._start(target)) is not None:
            return found
        if remaining_pins <= 0:
            return None
        lowest = min(
            (z for z, r in enumerate(target.layers)
             if any(c[0] == "c" for c in r)),
            default=0,
        )
        if lowest == 0:
            return None
        five = self.rules.height == 5
        pushed_shapes = (
            stack_predecessors(
                self.rules, target, grounded=True,
                limits=pin_prefix_limits(target),
            ) if five else self.predecessors(target)
        )
        for pushed in pushed_shapes:
            if five:
                fams = pin_families(
                    self.rules, pushed,
                    check_output=not self.certificate_first,
                )
                for fam in fams:
                    r = self._family_recipe(fam, lowest, remaining_pins - 1)
                    if r is not None:
                        return r
            else:
                for src in pin_predecessors(self.rules, pushed):
                    r = self._tail(src, remaining_pins=remaining_pins - 1)
                    if r is not None:
                        return r
        return None
```

**定理 2.3（任意高度四象限 `Solver4` 的完备性与可判定性）。** 对任意共同高度上限 $H\ge2$ 与任意给定 `4qHl` 目标 $T$：
1. 若 $T$ 可制造，则要么 $T$ 可直接拆作两份带柱构造或局部构造的两列半形经单次 `Swap` 生成，要么按逆推 `Pin` 家族和可剥离 `Stack` 上料可在有限深度内回到这样的合法交换起点；
2. 该算法在任意高度下不依赖任何预编译全图或半形查找目录，且对任意合法 `4qHl` 都能输出经过物理引擎一步步验算通过的消费式制造证书。

实际在仓库的 590 个带空洞含晶列测试与 8 至 18 层高难样本检验中，这套完全脱目录的逆推算法全部精确通过并输出了完整的制造步序。

## 文献来源与参考卷索引

| 本文范围 | 主题内容 | 完整参考证明卷定位 |
|---|---|---|
| 第 2.1–2.2 节 | `4q4l` 两列半形、低部改写与一次尾针紧确见证 | [07-14 四层尾针与低部改写](../../proofs/07-reductions.md#s07-14-four)、[02-08 一次尾针见证](../../proofs/02-four-quadrants.md#s02-08) |
| 第 3 节 | `4q5l` 四类半形局部构造、堆叠约化与两次尾针紧确界 | [02-03 五层半形的局部构造](../../proofs/02-four-quadrants.md#s02-03)、[01-11 堆叠约化](../../proofs/01-foundations.md#s01-11)、[07-14 五层紧确界及两针见证](../../proofs/07-reductions.md#s07-14-five) |
| 第 4 节 | `4qHl` 通用带柱列、半边候选必要性、零尾针起点与整图逆推 | [02-11 带柱列](../../proofs/02-four-quadrants.md#s02-11)、[02-12 半边候选必要性](../../proofs/02-four-quadrants.md#s02-12)、[02-13 两列前态](../../proofs/02-four-quadrants.md#s02-13)、[02-14 零尾针起点](../../proofs/02-four-quadrants.md#s02-14)、[02-16 整图逆推](../../proofs/02-four-quadrants.md#s02-16) |
