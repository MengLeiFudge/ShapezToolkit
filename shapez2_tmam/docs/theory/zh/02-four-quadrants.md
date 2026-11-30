# TMAM 理论 II：方形全图形：四层、五层与任意层

**摘要。** 在经典四象限（方形）中，我们如何发现不用建造动辄数万行的“半形查找字典”，仅靠一台轻量逆推引擎就能解出任意高度（普通 $H=4$、疯狂 $H=5$ 直至任意高 $H\ge2$）的全部可制图形？核心灵感来自一个关键观察：既然四象限永远属于稳态类 $\mathcal{K}$，最后一次 `Swap` 之后的所有操作都能“逆向剥洋葱”——先剥去标准单层 `Stack`，再按固定晶体高度分类逆解 `Pin`，直到把底座拆成左右各自独立的两列半形。本文用图解与完整注释代码串起这一发现链，并直观解释为什么 `4q4l` 尾部最多只需 $1$ 次顶针，而 `4q5l` 恰好紧确需要至多 $2$ 次。

**关键词：** 四象限；`4q4l`；`4q5l`；发现路线；无目录逆推；最少尾针紧确界；`Solver4`

## 从暴力搜索碰壁到“剥洋葱逆推”的发现之路

> **游戏直觉：** 如果想让程序造出一个 5 层高、带跨界晶拱的方形零件，正面挨个试“先做谁、再切谁、再堆谁”状态多到存不下。可只要倒过来看“最后一步”，局面瞬间清澈了！

顺着下面这条思路，你就知道我们为什么能彻底砍掉大字典，直接用无目录逆推收服全部四象限：

```flow
caption: 四象限无目录求解器 Solver4 的思考与发现路线
start: 困惑：4q5l、4qHl 全图状态多到爆炸，枚举所有半形拼合根本存不下
down: 关键观察 1（来自第 I 篇）：四象限永远稳在 K 类！
step: 最后一个 Swap 之后，所有 Stack 都可以无损约化成“单层 N/P 补料” | 不会在末尾通过晶碎暗渡陈仓
down: 关键观察 2：反着从目标“倒推剥洋葱”
step: 剥掉表层可拆下的 N/P -> 剩下的晶体怎么升上来？靠有限次 Pin 压回 | 按顶层晶掩码打包成离散 Pin 族
down: 关键观察 3：剥到最后只剩两列的小半块，小半块能不能直接本地判断？
branch:
  ok: 4q4l 普通模式 | 只验规则 A + 稳定性，直接过关
  ok: 4q5l 疯狂模式 | 仅需 4 类本地小模板全覆盖
  ok: 4qHl 任意高度 | 带柱列构造按列逐一搭出
endbranch
```

下表总结了这套架构在三档难度下已经证明落地的精度与对应源码模块：

| 模型规格 | 两列半形怎么判/造 | 尾部最少顶针次数（已证紧确上界） | 核心源码文件 |
|---|---|---|---|
| `4q4l`（普通模式） | 规则 A + 稳定性直接充要判定 | 至多 **$1$** 次（存在必用 $1$ 针见证） | `corners.py`、`solver4.py` |
| `4q5l`（疯狂模式） | 4 类本地模板覆盖全部两列半形 | 至多 **$2$** 次（`z4` 含保留晶时最多 $2$ 次） | `corners.py`、`solver4.py` |
| `4qHl`（任意高度） | 通用带柱列直接构造（无查找目录） | 由目标最低可保晶层上界收敛 | `solver4.py`、`inverse.py` |

## 四象限四层（`4q4l`）：两列直判与 1 次尾针封顶

> **游戏直觉：** 四层高的方形半边才 $2\times 4 = 8$ 个格子！空间实在太窄，根本放不下“先藏高晶、切走柱子让它掉一格”那种花招。只要两根柱子各自满足规则 A，拼在一起又不会自己散架，就一定做得出！

### 2.1 为什么两列半形在四层下完全不需要查表？

把任意四层两列半形旋到 `q0, q1` 位置。检查它能不能制造，就像下面两个并排对比一样直观——只需确认“列列守规矩（规则 A）”且“整体能坐稳（`stable_half`）”：

```shapegrid
caption: 四层两列半形的直判对比：右图虽然两列拆开都能通过，合起来时 z3-q1 与 z2-q1 没有下挡一起散架；左图则可直接由角柱法搭出
title: 合法可造两列半形
badge: ok 规则 A + 稳定
cols: q0 q1
z3: N  C
z2: N  N
z1: P  N
z0: N  N
note: q0 补底针后直建，q1 晶下紧贴双 N
---
title: 整体失稳半形
badge: fail 右上整片无下挡
cols: q0 q1
z3: .  C!
z2: .  N!
z1: N  .
z0: N  .
note: (z2,q1) 下方全空且不贴 q0，一放手就塌
```

```python
# 文件：shapez2_tmam/synthesis/corners.py
def accepts_half(self, target: Shape) -> bool:
    """四层两列半形充要判据：只需验证 q0/q1 遵守规则 A 且整体稳定。"""
    # 先核对这是个只占前两列的标准半形
    if any(cell != EMPTY for row in target.layers for cell in row[2:]):
        raise ValueError("两列判据只接受 q0/q1；其他方向先旋转")
    # 第 1 关：q0、q1 每列各自过一遍第 I 篇的四条铁律（规则 A）
    for q in (0, 1):
        if not self.admissible(tuple(row[q] for row in target.layers)):
            return False
    # 第 2 关：两列拼在一起时整块静止不塌，即可直接由角构建出
    return self.stable_half(tuple(row[:2] for row in target.layers))
```

### 2.2 为什么 `4q4l` 尾部至多只需 1 次顶针？

**定理 2.1（`4q4l` 的 1 次尾针紧确界）。** 任意合法的 `4q4l` 目标，总存在一段尾部最多使用 **$1$** 次 `Pin` 的制造配方；且存在需要用足 $1$ 次顶针的目标（从任何合法交换起点出发都绕不开这 $1$ 次）。

这背后的游戏道理非常简洁：如果四层图形在尾部执行了两次 `Pin`，那么在最后交换起点时，最终要留到目标里的晶体只能趴在 `z0` 或 `z1` 层；而两列半形天生就能在准备阶段预先给地面晶体底下垫好 `P` 抬升一次再交换，所以第 2 次尾针完全多余！唯一逼得非用那最后 $1$ 次尾针不可的，是下图的“跨半晶门拱”——四列全部连成悬挑冠，且底层 `P` 必须在最后一起集体顶上来：

```shapegrid
caption: 4q4l 恰需 1 次尾针的最小跨半门拱见证：左右两半先各自建好低 1 层的骨架并交换拼合，再用最后一次 Pin 一口吻抬起全拱并补出四底针
title: 1 次尾针前置起点 B
cols: q0 q1 | q2 q3
z3: .  .  | .  .
z2: N  N  | N  N
z1: N  C  | N  .
z0: C  N  | .  N
note: 两半分别稳定可制，Swap 接成整环
===> 末尾一次 Pin
title: 最终目标 T（必须至少 1 次尾针）
badge: info 紧确 1 针下界
cols: q0 q1 | q2 q3
z3: N  N  | N  N
z2: N  C  | N  .
z1: C  N  | .  N
z0: P  P  | P  P
note: 任何两半直切都会切断悬拱，只能尾针集体抬升
```

## 四象限五层（`4q5l`）：四把模板刷与紧确 2 次尾针界

> **游戏直觉：** 高度涨到 5 层后，半边里第一次出现了“一格晶体悬在空洞上方，需要靠相邻废弃列暂时扛住、切完才稳住”的精密装配。好在所有变化逃不出下面四套现成模板。

当高度为 $5$ 层时，光判断“稳定 + 规则 A”不再够了——还必须知道怎么一步步把它搭出来。以下四把刷子精准覆盖了全部可制作的 `4q5l` 两列半形：

```shapegrid
caption: 4q5l 两列半形全部四类本地构造（全部满足规则 A 与 z0 非空基础）：直建、低层转交、外柱脚手架、顶层安全追加
title: 1. 规则直建
badge: ok 按列直接堆砌
cols: q0 q1
z4: .  C
z3: .  N
z2: .  N
z1: P  .
z0: N  N
note: 两列各守独立规则即可
---
title: 2. 底端垫晶接力
badge: info z0-z1 借邻支撑
cols: q0 q1
z4: .  .
z3: N  C
z2: N  N
z1: C! N
z0: N  N
note: 借另一侧低层晶体稳住悬臂
---
title: 3. 外柱脚手架
badge: warn 借弃侧暂撑
cols: q0 q1 | 弃
z4: N  C  | N
z3: .  N  | N
z2: .  N  | N
z1: .  .  | N
z0: N  N  | N
note: 切走弃侧柱时，主列仍通地
---
title: 4. 顶部安全追加
badge: ok 降格建底再补顶
cols: q0 q1
z4: N! N!
z3: N  N
z2: C  .
z1: N  N
z0: N  N
note: 先做 z0-z3，再堆入 z4 普通顶盖
```

在尾部顶针次数方面，通过将最高层的可替代晶帽改写为普通角或提前融入准备阶段，五层的最坏最少尾针次数由保守上界 $3$ 次严格压到**紧确 $2$ 次**：

**定理 2.2（`4q5l` 尾部最少顶针紧确界等于 2）。** 任意合法的 `4q5l` 目标，均存在一种尾针次数不超过 **$2$** 次的完整制造配方；且仅当最高层（`z4`）带有无法提前预设的保留晶体时才可能迫不得已用到第 $2$ 次顶针（不存在需要 $3$ 次尾针的四象限五层目标）。

```shapegrid
caption: 在 4q5l 中用“顶盖替换”消去第三次 Pin：把高处的辅助删晶盖子换成普通角（或直接降一格预设在合理底座上），省掉一整步尾针
title: 冗余的 3 针思路
badge: fail 可压减 1 针
cols: q0 q1 | q2 q3
z4: C! .  | .  .
z3: N  N  | N  N
z2: .  C  | .  .
z1: N  N  | N  N
z0: P  P  | P  P
note: 为了压低 z2 晶体特意多顶掉 z4-C
===> 顶盖替换为普通角并降格
title: 压缩为至多 2 针起点
badge: ok 至多 2 次尾针
cols: q0 q1 | q2 q3
z4: N  .  | .  .
z3: .  C  | .  .
z2: N  N  | N  N
z1: P  P  | P  P
z0: N  N  | .  .
note: 保留稳定地面底座，两针以内到达同一目标
```

## 任意高度 `4qHl`：无目录逆推全算法 `Solver4`

> **游戏直觉：** 等到高度变成 $8$ 层、$12$ 层、$18$ 层时，再想手写模板枚举已经完全不现实了。`Solver4` 的聪明之处在于“缺啥补啥、遇 `Pin` 归族”：先把能拆成两半的尾巴剥净；真卡住必须用 `Pin` 时，按“顶层哪些位置放着晶体”把万亿级前态压成少数离散家族，逐层向下直抵可拆分底座！

先看整台 `Solver4` 的决策流水线图，再对照精简注解源码一步步走完：

```flow
caption: Solver4 在任意共同高度 H 下的完整执行决策流
start: 输入任意 4 象限 H 层目标 target | 先用 check_target 和 in_support_class 排除不满足规则 A 或脱离 K 类的图形
down: 根据目标最低/最高晶层位置算出严格 pin_bound（5 层以内 <= 2）
check: _start(target)：剥去可逆末尾 Stack 后，能否沿切线 0 或 1 拆成两个可造两列半形？
branch:
  ok: 命中 _start -> 直接返回 | 用 Constructor.half 造好两半 Swap 后 _finish 逐层补料
  step: 需走尾部 Pin -> 进入 _tail 递归 | 用 stack_predecessors 剥 N/P 壳后枚举离散 Pin 前态
endbranch
```

下面是 `solver4.py` 主入口 `solve` 与直拆接口 `_start` 的核心源码（含逐行中文注解）：

```python
# 文件：shapez2_tmam/synthesis/solver4.py
class Solver4:
    def solve(self, target: Shape) -> Result:
        """无目录完整求解：先静态秒排，再按紧确 pin_bound 逆推有限尾部。"""
        self.constructor.halves.clear()
        # 1. 先检查单列规则 A（第 I 篇）与合法字符格式
        if (rejected := self.constructor.check_target(target)) is not None:
            return rejected
        # 2. 四象限可制造必在 K 类，脱离 K 类立刻宣布无解
        if not in_support_class(self.rules, target):
            return Result("unsolvable", None, "四象限可制作图形须在 K 类")
        # 3. 找出所有含晶体的层号，计算理论上绝对无需超过的最少顶针上限
        clayers = [
            z for z, r in enumerate(target.layers)
            if any(c[0] == "c" for c in r)
        ]
        pin_bound = min(clayers[0], max(0, clayers[-1] - 1)) if clayers else 0
        if self.rules.height in (4, 5):
            # 四层必 <= 1；五层仅当 z4 顶层有保留晶时才可能需要第 2 针
            pin_bound = min(pin_bound, 2 if 4 in clayers else 1)
        # 4. 启动有界递归逆推（绝不截断合法解，也不做无限盲搜）
        recipe = self._tail(target, remaining_pins=pin_bound)
        if recipe is not None:
            return Result("solved", recipe, "统一双半形与有界尾部")
        return Result("unsolvable", None, "已穷尽局部起点及有界尾部")

    def _start(self, target: Shape) -> Recipe | None:
        """尝试剥去一段合法 Stack 壳之后，沿两个切向拆成两半直接造出。"""
        tall = self.rules.height > 5
        for prefix in (self.predecessors(target) if tall else (target,)):
            for start in range(2):
                # 矮层直接算出唯一最小起点；高层枚举合法 N/P 前缀
                src = prefix if tall else minimal_start(
                    self.rules, target, start
                )
                if src is not None:
                    found = self.constructor.paired_halves(src, start)
                    if found is not None:
                        return self._finish(found, target)  # 逐层追加回 target
        return None
```

而一旦目标带跨半卡榫必须走 `_tail`，程序绝不暴力枚举全部 `Pin` 前态，而是分别在 `5` 层与任意高层走最优压缩分支：

```python
# 文件：shapez2_tmam/synthesis/solver4.py
    def _tail(
        self, target: Shape, *,
        skip_start: bool = False, remaining_pins: int = 3
    ):
        """先剥离一次或多次可逆 Stack，再向更低层的 Pin 家族/前态递归。"""
        # 只要还能直接拆成两半并补上末尾，就立刻收手返回配方
        if not skip_start and (found := self._start(target)) is not None:
            return found
        if remaining_pins <= 0:
            return None
        lowest = min(
            (z for z, r in enumerate(target.layers)
             if any(c[0] == "c" for c in r)),
            default=0,
        )
        if lowest == 0:  # 保留晶体已触地，无法再继续把尾巴往 Pin 上退一步
            return None
        five = self.rules.height == 5
        # 先把这一段表面上可能通过基础 Stack 补出来的普通格与针剥干净
        pushed_shapes = (
            stack_predecessors(
                self.rules, target, grounded=True,
                limits=pin_prefix_limits(target),
            ) if five else self.predecessors(target)
        )
        for pushed in pushed_shapes:
            if five:
                # 5 层用离散 PinFamily 打包同顶层晶掩码的前态，免去大量重复搜索
                fams = pin_families(
                    self.rules, pushed,
                    check_output=not self.certificate_first,
                )
                for fam in fams:
                    r = self._family_recipe(fam, lowest, remaining_pins - 1)
                    if r is not None:
                        return r
            else:
                # 任意更高层直接用保序逐列逆像 pin_predecessors 精确回退
                for src in pin_predecessors(self.rules, pushed):
                    r = self._tail(src, remaining_pins=remaining_pins - 1)
                    if r is not None:
                        return r
        return None
```

**读懂这段代码：**
- `pin_bound` 在入口就锁死了递归最大深度（`4q4l` 不超过 `1`、`4q5l` 不超过 `2`、`4qHl` 不超过最低晶层号与同列空隔约束）；
- `_start` 总是先于 `Pin` 检查能否立即拆分两半，因此一找到可用交换底座便直接用 `_finish` 沿 `Stack` 铺回目标；
- 在五层用 `pin_families`、在更高任意层用 `CornerBuilder` 带柱构造配合 `pin_predecessors`，实现从 `H=2` 到任意层高全程无预编译半形字典的完备求解。

**定理 2.3（任意高度 `4qHl` 的完备性与可判定性）。** 对任意共同高度上限 $H\ge2$ 与任意给定 `4qHl` 目标 $T$：若 $T$ 可制造，则沿着可剥离 `Stack` 与有限次 `Pin` 逆推必然能回到一对可独立建造的带柱两列半形交换起点，并由 `Solver4` 输出每步经过物理引擎验算通过的真实制造配方；若搜索穷尽仍无匹配，则目标在物理上严格不可制作。

## 文献来源与参考卷索引

| 本文范围 | 主题内容 | 完整参考证明卷定位 |
|---|---|---|
| 第 2 节 | `4q4l` 两列半形、低部改写与一次尾针紧确见证 | [07-14 四层尾针与低部改写](../../proofs/07-reductions.md#s07-14-four)、[02-08 一次尾针见证](../../proofs/02-four-quadrants.md#s02-08) |
| 第 3 节 | `4q5l` 四类半形局部构造、堆叠约化与两次尾针紧确界 | [02-03 五层半形的局部构造](../../proofs/02-four-quadrants.md#s02-03)、[01-11 堆叠约化](../../proofs/01-foundations.md#s01-11)、[07-14 五层紧确界及两针见证](../../proofs/07-reductions.md#s07-14-five) |
| 第 4 节 | `4qHl` 通用带柱列、半边候选必要性、零尾针起点与整图逆推 | [02-11 带柱列](../../proofs/02-four-quadrants.md#s02-11)、[02-12 半边候选必要性](../../proofs/02-four-quadrants.md#s02-12)、[02-13 两列前态](../../proofs/02-four-quadrants.md#s02-13)、[02-14 零尾针起点](../../proofs/02-four-quadrants.md#s02-14)、[02-16 整图逆推](../../proofs/02-four-quadrants.md#s02-16) |
