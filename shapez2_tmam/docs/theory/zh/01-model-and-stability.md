# TMAM 理论 I：游戏物理规则与求解器底座

**摘要。** 面对一个任意的 Shapez 2 目标图形，机器操作组合成千上万，求解器凭什么不用“瞎碰乱搜”就能直接算出答案？本文从工程与玩家双重视角还原第一阶段的核心发现路线：先通过观察游戏的粘连特性，把切半、堆叠、结晶、顶针四套看似独立的物理现象**全部收拢成同一个“单次重力结算 $F$”**；再用“悬空支撑图有没有无针闭环”把图形世界劈成三类阵营；最后顺着单列掉落规律抽出四条“不用看其余列就能一票否决”的列铁律（规则 A），并看穿为什么标准四象限无论建多少层都永远离不开稳态闭包 $\mathcal{K}$。

**关键词：** Shapez 2；发现路线；单次结算；支撑图；规则 A；$\mathcal{K}$ 类闭包；Python 注解源码

## 怎么发现不用“硬搜全图”的？——第一篇的探索路线

> **游戏直觉：** 如果你写程序去正向尝试“先结晶、再旋转、再切、再堆叠……”，哪怕只做 5 步，组合数量就已经爆炸。破局的第一步永远是找“不变量”和“统一底层引擎”：机器看着花样多，物理结算其实只有一招！

在动手设计合成算法之前，我们先顺着下面的推理链条一步步把庞大的游戏宇宙缩成可以计算的骨架：

```flow
caption: 第一篇的发现路线：先统一物理引擎，再抽出无需全图搜索的局部铁律
start: 困惑：机器组合太多，正向搜索直接爆炸 | Cut、Stack、Pin、Crystal 看起来各有各的掉落规则
down: 核心观察 1：所有“落下来怎么碎、怎么停”竟跑同一段代码
step: 把五种机器拆成“预处理 + 单次结算 F” | 真正触发重力的只有 collapse() 一个核心函数
down: 核心观察 2：为什么有的悬空结构居然不会塌？
step: 用“支撑图有没有无针环”划分三种世界 | 接地 G、含针稳态环 K\G、悬空无针环 非K
down: 核心观察 3：有些形状只看单根柱子就违背物理
branch:
  ok: 四条列规则 A | 瞬间淘汰大半非法目标，不搜其余列
  ok: 四象限 K 闭包 | 证明 4 分柱无论多高都做不出无针环
endbranch
```

## 图形编码与粘连：三种角色决定一切物理

把一个 $n$ 象限、最多 $H$ 层的图形沿圆周切开铺平，就是一个高 $H$ 行（底为 `z0` 地面层、顶为 `z(H-1)`）、宽 $n$ 列（环状首尾相连，$q_0 \sim q_{n-1}$）的二维网格。研究算法时，机器不关心红绿蓝配色也不关心圆方星角形——每个格子只有四个角色：

```shapegrid
caption: 三类核心材料的粘连规则一目了然：普通角只横粘，晶体横竖通粘，顶针谁都不粘
title: 普通角 N：只横不竖
badge: info 横向同组
cols: q0 q1 q2
z1: .  N  .
z0: N  N  .
note: z0 的两 N 同组；z1 不粘 z0
---
title: 晶体 C：横竖全粘
badge: warn 上下同碎
cols: q0 q1 q2
z1: .  C  .
z0: C  C  .
note: 一动全碎，竖向整串连通
---
title: 顶针 P：绝对孤立
badge: info 永不粘连
cols: q0 q1 q2
z1: N  P  N
z0: P  P  P
note: 每个 P 永远自成单格组
```

这一条粘连规律在仓库物理引擎 `Rules.groups` 里是如何用短短三十行代码实现的？下面加上逐行注释带你看懂它与游戏画面的一一对应：

```python
# 文件：shapez2_tmam/synthesis/physics.py
class Rules:
    def groups(self, cells: dict[Position, str], *, fused: bool = False):
        """按游戏规则划出最大粘连组（fused=True 时只找纯粹相连的晶体串）。"""
        seen: set[Position] = set()          # 记录已经分好组的格子坐标
        result: list[list[Position]] = []    # 返回由所有粘连组构成的列表
        for pos in cells:
            # 若已访问，或在纯融晶模式下面对非晶体，跳过
            if pos in seen or (fused and cells[pos][0] != "c"):
                continue
            queue, group = [pos], []         # 用广度/深度队列找整个连通块
            seen.add(pos)
            while queue:
                z, q = queue.pop()
                group.append((z, q))
                if cells[z, q] == PIN:       # 游戏铁律 1：顶针 P 谁都不粘，立即止步
                    continue
                # 游戏铁律 2：同一层左、右相邻格（圆环取模），只要非 P 就能横向粘住
                for nq in ((q - 1) % self.quadrants, (q + 1) % self.quadrants):
                    np = (z, nq)
                    if np in cells and np not in seen and cells[np] != PIN:
                        if not fused or cells[np][0] == "c":
                            seen.add(np); queue.append(np)
                # 游戏铁律 3：只有晶体 C 才能和同列正上、正下的另一颗晶体竖直粘连
                if cells[z, q][0] == "c":
                    for nz in (z - 1, z + 1):
                        np = (nz, q)
                        if (np in cells and np not in seen
                                and cells[np][0] == "c"):
                            seen.add(np); queue.append(np)
            result.append(sorted(group))
        return result
```

**读懂这段代码：**
- `fused=True` 专用于**切刀跨缝**或**顶针触顶**时找出整串会一起震碎的晶体（`cells[pos][0] == "c"`）；
- `fused=False` 用于计算**重力掉落单位**——一整组要么全不动，要么同时失稳（其中任何晶体在开始移动那一刻瞬间灰飞烟灭）。

## 五种机器加工与单次重力结算 $F$

> **游戏直觉：** 玩家在车间摆五种机器时，只需记住一句口诀——**`Rotate` 和 `Crystal` 无重力；`Cut`、`Stack`、`Pin` 先各自删掉跨缝或超高部分再触发一次重力；只有 `Swap` 是左右分开结算完之后“零重力直接拼起来”！**

先用一张直观的对比图看清最核心的三个操作 `Cut`、`Pin`、`Swap` 到底怎么修改格子，以及在哪里触发融晶删除与重力：

```shapegrid
caption: Cut、Pin 与 Swap 的预处理与重力时机对照（红色虚线 ┆ 为切缝，红框 × 为融晶立即销毁）
title: 1. Cut 切半（跨缝晶体整串碎）
cols: q0 q1 | q2 q3
z1: N  C! | C  N
z0: N  N  | N  N
note: 切走右半时 z1-q1 晶连带销毁，再结算左边
---
title: 2. Pin 顶针（触顶晶融删，底补 P）
cols: q0 q1
z2: C! N
z1: C! .
z0: N  N
note: 抬升 1 层，z2-q0 触顶连带 z1-q0 碎，底补 P
---
title: 3. Swap 交换（先分切，后无重力拼）
cols: q0 q1 | q2 q3
z1: N  N  | C  N
z0: N  .  | C  N
note: 左右先分别经历 Cut 稳态，拼合时不再结算
```

而所有机器在预处理后都会进入同一个函数 `collapse()`（记作单次物理结算算子 $F$）。下图演示一个右侧整体悬空的图形如何经过 `collapse()` 的标准四步稳下来：

```shapegrid
caption: 单次物理结算 F（collapse）全过程：失稳组里的晶体当场碎光，普通角分列落稳后重新粘合
title: 原输入（右半组悬空）
badge: warn 待结算
cols: q0 q1 q2 q3
z2: .  .  C! N!
z1: N  .  C! N!
z0: N  .  .  .
note: q0 两格接地；右半组下方全是空的
===> ① 晶体随动销毁
title: 晶体变 × 消失，N 自由下落
cols: q0 q1 q2 q3
z2: .  .  ×  N
z1: N  .  ×  N
z0: N  .  .  .
note: 整个悬空组中的 C 清零，余下 N 按列下跌
===> ② 落稳写回
title: F(X) 最终稳态输出
badge: ok 稳定
cols: q0 q1 q2 q3
z2: .  .  .  .
z1: N  .  .  N
z0: N  .  .  N
note: q3 两格落至 z0-z1，全图静止
```

对应 `physics.py` 里的 `collapse()` 核心逻辑非常简单，按三步就能读完：

```python
# 文件：shapez2_tmam/synthesis/physics.py
def collapse(
    self, cells: dict[Position, str], *, fused: tuple[Position, ...] = ()
) -> dict[Position, str]:
    """单次重力结算 F：先删 fused 晶体，再拆悬空组并碎晶、垂直下落写回。"""
    # 第 1 步：删去跨切缝或触顶融晶的 fused 格子
    work = {pos: cell for pos, cell in cells.items() if pos not in fused}
    # 第 2 步：划分当前最大粘连组，并找出能靠地面或互锁撑住的“静止集合”
    groups = self.groups(work)
    stationary = self.stationary(work, groups)
    moving: dict[Position, str] = {}
    for g in groups:
        if g not in stationary:
            for pos in g:
                cell = work.pop(pos)  # 悬空组整体离开原位
                if cell[0] != "c":    # 晶体只要随组移动就瞬间碎裂消失！
                    moving[pos] = cell
    # 第 3 步：其余普通角 N 与针 P 按列从低到高自由下落，撞到固定格即停
    for (z, q), cell in sorted(moving.items()):
        drop_z = z
        while drop_z > 0 and (drop_z - 1, q) not in work:
            drop_z -= 1
        work[drop_z, q] = cell
    return work
```

**读懂这段代码：**
- `stationary(work, groups)` 只需按反向支撑队列扫一遍，就能同时认出“接地积木”和“半空相互卡死的稳态环”；
- 普通角 `N` 和针 `P` 下落时按 `sorted(moving.items())` 从低层往高层放（`drop_z` 从高往低找空位，且不能穿过比它低的固定格），这样低格先占坑、高格顺势落在低格头上。

## 把稳定世界一分为三：接地、含针环与无针环

> **游戏直觉：** 一块悬空的积木为什么有时掉、有时竟然卡在半空死都不掉？求解器先给所有稳定图形做个“X 光片”——画一张上格压下格的有向箭头图（支撑图），立刻看出全世界就分这三种地形。

```shapegrid
caption: 游戏物理世界里的三类稳定结构对比：是否靠顶针或地面撑住，决定了后续堆叠会不会踩雷
title: 1. 完全接地 G
badge: ok 永不踩雷
cols: q0 q1 q2
z2: N  N  .
z1: N  .  .
z0: N  .  .
note: 每一块沿着下压都能摸到 z0 地面
---
title: 2. 含针稳态环 K \ G
badge: info 需注意低针
cols: q0 q1 q2
z2: N  N  .
z1: P  N  .
z0: N  .  .
note: 有局部循环或绕针卡榫，但针托死下挡
---
title: 3. 悬空无针环 非 K
badge: warn 高危黑科技
cols: q0 q1 q2
z4: C  N  N
z3: C  .  N
z2: C  N  N
z1: .  .  .
z0: N  .  .
note: 仅靠 N/C 互卡成环，不经针不经地（6q5l 起出现）
```

程序怎样用短短几行队列代码把 $\mathcal{K}$ 类（接地 + 含针稳态）从“危险分子”里筛出来？秘密在于从 `z0` 地面（以及当 `grounded=False` 时附带所有顶针 `P`）逆向向上传播“已被牢牢托住”的标记：

```python
# 文件：shapez2_tmam/synthesis/support.py
def in_support_class(rules: Rules, target: Shape, *, grounded: bool = False):
    """判 K 类（grounded=True 时严格判完全接地 G 类）：能否全部溯源到底。"""
    cells = rules.cells(target)
    # 若某根针坐着空位（除了 z=0 地面），物理上根本立不住，直接返回 False
    if any(
        cell == PIN and z and (z - 1, q) not in cells
        for (z, q), cell in cells.items()
    ):
        return False
    # 初始已托住种子：所有 z=0 地面格；若放宽判 K 类，则每根针 P 也算支撑种子
    seeds = {
        pos for pos, c in cells.items()
        if pos[0] == 0 or (not grounded and c == PIN)
    }
    seen, queue, n = set(seeds), deque(seeds), rules.quadrants
    while queue:
        z, q = queue.popleft()
        # 1. 正上方一格直接坐我头上，一定被托住
        nexts = [(z + 1, q)]
        # 2. 若我不是针，同层左邻、右邻和我粘成一个整体（除非对面是针）
        if cells[z, q] != PIN:
            nexts.extend(
                (z, nq) for nq in ((q - 1) % n, (q + 1) % n)
                if cells.get((z, nq), PIN) != PIN
            )
        # 3. 晶体连晶体不仅向上托，若上晶已被托住也会反过来拉住下晶（竖向粘连）
        if cells[z, q][0] == "c" and cells.get((z - 1, q), PIN)[0] == "c":
            nexts.append((z - 1, q))
        for pos in nexts:
            if pos in cells and pos not in seen:
                seen.add(pos); queue.append(pos)
    return len(seen) == len(cells)  # 全部格子都能从种子走到才算安全过关
```

**定理 1.1（无环或只含针环时一次结算必稳定）。** 如果一个图形在重力前的支撑图没有无针有向环（允许有含针环），那么经受一次结算 $F(X)$ 之后必定稳稳落入 $\mathcal{K}$（完全无环时落入 $\mathcal{G}$），且再来一次结算也不会发生任何改变：$F(F(X)) = F(X)$。

**证明。** 固定不动的组中若无无针环，向下追溯支撑边必抵达地面或含针环。所有下落丢晶后的单层移动块或针停在地面或固定/已落稳块上，层级严格向下连通上述支点；结尾合组收缩非针组不吞并独立针，从而输出保持稳定并满足幂等性。证毕。

## 列内四条铁律：不用搜全图，先看单列就一票否决

> **游戏直觉：** 就像数独里行内绝对不能出现两个相同的数一样，在 Shapez 2 里哪怕左右邻居随便帮衬，把**某一列单独切出来**也必须守住四条底层物理铁律——只要一列破戒，整张图立刻判死刑！

任何能造出来的合法目标（除全空图形外，第 `z0` 层不能全空），单把任意一列拿出来从底 `z0` 往上数，必须遵守以下四条**列规则（规则 A）**：

```shapegrid
caption: 规则 A 查杀的四类天生非法单列（不管其余象限长成什么神仙样子，出现这四列之一必无解）
title: 1. 高空坐空针
badge: fail P 下悬空
z2: N
z1: P!
z0: .
note: z>0 的 P 下方必非空
---
title: 2. 外侧针上长晶
badge: fail 晶下有隔针
z3: C!
z2: P
z1: N
z0: N
note: 离开地针前缀后禁出晶
---
title: 3. 隔空晶体踩 P/C
badge: fail 下挡不是 N
z3: C!
z2: .
z1: C
z0: N
note: 跨空隙晶体下方首格须是 N
---
title: 4. 双晶缺双 N 搭桥
badge: fail N 不足两枚
z3: C!
z2: .
z1: N
z0: C
note: 隔空双晶间须有两 N 且 C 上非空
```

对照上面的图再看仓库里的静态拦截器 `CornerBuilder.admissible`，每一条判断都精确对应刚才图里的红框禁忌：

```python
# 文件：shapez2_tmam/synthesis/corners.py
@staticmethod
def admissible(cells: tuple[str, ...]) -> bool:
    """检查单列能否存在：针前缀、外侧针无晶、跨空晶下为 N、双晶桥接。"""
    prefix = True       # 是否仍在地面 z0 开始的连续针前缀 P,P,... 里
    outside_pin = False # 是否已经在非针格上面出现过外侧顶针 P
    below = EMPTY       # 当前格正下方最近的一个非空材料
    lower = -1          # 上一颗出现过的晶体层号（-1 表示尚未出现）
    ordinary = 0        # 两颗晶体之间累积经过的普通角 N 数量
    gap = False         # 两颗晶体之间是否夹过空格
    for z, cell in enumerate(cells):
        if cell == PIN:
            if z and cells[z - 1] == EMPTY:   # 违例 1：高空针坐空位
                return False
            outside_pin |= not prefix         # 只要离开地针区，标记“出现外针”
        else:
            prefix = False
        if cell[0] == "c":
            if outside_pin:                   # 违例 2：外针上方绝不可能生晶
                return False
            if z and cells[z - 1] == EMPTY and (
                below in (EMPTY, PIN) or below[0] == "c"
            ):                                # 违例 3：跨空洞晶体脚下须是 N
                return False
            if lower >= 0 and gap and (
                ordinary < 2 or cells[lower + 1] == EMPTY
            ):                                # 违例 4：隔空双晶须隔 >=2 枚 N
                return False
            lower, ordinary, gap = z, 0, False
        elif cell == EMPTY:
            gap = True
        elif cell != PIN:
            ordinary += 1
        if cell != EMPTY:
            below = cell
    return True
```

## 为什么四象限永远逃不出 $\mathcal{K}$ 类？

> **游戏直觉：** 想造出悬空不塌的无针闭环，至少得像“左墙压中块、右墙拉左墙、中间还要挖出夹心”一样拐好几个弯。四象限总共才 4 根柱子围成一个紧巴巴的小圈，随便横着摆一排就已经把半圈全堵死了——历史融晶路径怎么切也穿不透这种“四列屏障”！

在 4 象限圆环上，任何想要脱离 $\mathcal{K}$ 的“无针环”，至少要求这一层的某些晶体能挡住重力、同时低层还要偷偷留出支撑空位。然而下面的图解揭示了 4 列圆环上无针环必定撞上的两面铁壁：

```shapegrid
caption: 四象限圆环上的两类融合屏障：只要某一层保留晶同层占两格，或一晶连三格普通条，这层就彻底封死，保护下层支点一路通地或通针
title: 屏障 1：同层双保留晶
badge: ok 整圈四邻域全封
cols: q0 q1 q2 q3
z2: C! .  C! .
z1: N  N  N  N
z0: N  .  .  .
note: q0 与 q2 的 C 闭邻域覆盖全环 4 列
---
title: 屏障 2：单晶连三格横条
badge: ok 横穿三邻域封死
cols: q0 q1 q2 q3
z2: C! N  N  N
z1: N  N  .  .
z0: N  .  .  .
note: 四列上任何跨层删除都穿不过该晶条
```

**定理 1.2（任意高度四象限支撑闭包 $\mathcal{R}(4, H) \subseteq \mathcal{K}$）。** 无论共有几层制造高度，四象限所有可制造图形永远不含无针有向环，统统位于稳态类 $\mathcal{K}$ 内。

**证明。** 按制造树归纳：基础供料、结晶与两列半切（两列之内不同非针组的高度区间不能互相穿插重叠）均落入 $\mathcal{K}$，且 `Stack` 与 `Rotate` 严密保持 $\mathcal{K}$。唯一可能离开 $\mathcal{K}$ 的是 `Pin`：若假设首次出现脱出 $\mathcal{K}$ 的固定组，其末端强连通分量必然构成无针环。根据四列圆环的无针环屏障引理，该环上必有一层形成“全环封锁屏障”（同层双保留晶，或单保留晶附着占至少三格的横条）；这种屏障自产生之日起随晶体同步抬升，彻底隔绝了此前顶针从上方破坏低层晶体支撑的路径，保证原支点一直通向地面或顶针，矛盾。证毕。

正是这条黄金保障，让下一篇能够用极优雅的无目录逆推彻底拿下所有高度的四象限图形！

## 文献来源与参考卷索引

| 本文范围 | 主题内容 | 完整参考证明卷定位 |
|---|---|---|
| 第 2–3 节 | 参数化物理规则、最大粘连组、`collapse` 单次结算算子 | [卷 01 `s01-02`](../../proofs/01-foundations.md#s01-02)、[`s01-09`](../../proofs/01-foundations.md#s01-09)、[`s01-12`](../../proofs/01-foundations.md#s01-12) |
| 第 4 节 | 无环支撑图一次稳定化与含针闭环扩张 | [卷 01 `s01-20`](../../proofs/01-foundations.md#s01-20) |
| 第 5 节 | 四条列内不变量（规则 A）与晶间隔断约束 | [卷 01 `s01-01`](../../proofs/01-foundations.md#s01-01)、[卷 09 `s09-02`](../../proofs/09-sources.md#s09-02-h1) |
| 第 6 节 | 四象限任意高度四列环融合屏障与 $\mathcal{R}(4,H)\subseteq\mathcal{K}$ | [01-05 四列环的融合屏障](../../proofs/01-foundations.md#s01-05-h3)、[01-06 历史支撑与制造树归纳](../../proofs/01-foundations.md#s01-06) |
