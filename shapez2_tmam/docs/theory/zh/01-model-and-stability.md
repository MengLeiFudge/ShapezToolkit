# TMAM 理论 I：游戏物理规则与求解器底座

**摘要。** 本文把 Shapez 2 的网格规则、五种机器加工和重力结算翻译为玩家直观语言与程序底座，说明为什么求解器能在不搜遍全游戏宇宙的前提下直接判定一个图形能不能做。核心脉络是“单次结算—三类拓扑—列内铁律—四象限不脱环”：所有常见加工中的重力都可以归结为同一套按反向支撑逐层剥离的单次结算 $F$；按粘连组是否有环，图形自然分成无环接地、含针环稳态和无针环互锁三类；每列内部的晶体间隙与顶针前缀必须满足四条列规则；最后解释为什么在经典四象限下，不管做多少层，任意可制作图形永远离不开含针或接地的稳态闭包 $\mathcal{K}$。

**关键词：** Shapez 2；物理结算；粘连与支撑图；列规则；$\mathcal{K}$ 类闭包；Python 求解器

## 1. 图形怎么编码：四类格子与粘连规则

> **游戏直觉：** 在 TMAM（真万用图形制造机）里，机器不关心角块涂了什么颜色、是圆还是方——只关心一个格子里站着的是**空位**、**普通角**、**晶体**还是**顶针**。

把一个 $n$ 象限、最多 $H$ 层的图形铺开，就是一个高 $H$ 行（底为 `z0` 层、顶为 `z(H-1)` 层）、宽 $n$ 列（环状首尾相连，$q_0 \sim q_{n-1}$）的网格。在我们的合成算法中，每个格子的角色只有四种：

| 游戏概念 | 短代码常见例子 | 论文图解符号 | 粘连能力（同层左邻 / 右邻） | 粘连能力（同列上下层） |
|---|---|---|---|---|
| 空格（Empty） | `--` | `·` | 不粘连 | 不粘连 |
| 普通角（Normal） | `Cu`、`Ru`、`Su`、`Wu` | `N` | **粘住**相邻普通角或晶体 | **不粘**上下层 |
| 晶体（Crystal） | `cr`、`cu`、`cc` | `C` | **粘住**相邻普通角或晶体 | **粘住**同列上下晶体 |
| 顶针（Pin） | `P-` | `P` | **绝不**水平粘连 | **绝不**竖直粘连 |

请特别记住“同层横向粘连、晶体额外竖向粘连、顶针完全孤立”这三条特性——后面所有**跨缝碎晶**、**悬空不塌**与**多步卡死**现象，全都从这三条特性长出来。在仓库的物理引擎中，`Shape` 保存逐层元组，`Rules` 按上述邻居规则通过广度优先搜索划分最大粘连组（融合分量）：

```python
# 文件：shapez2_tmam/synthesis/physics.py
class Rules:
    def groups(self, cells: dict[Position, str], *, fused: bool = False):
        """把非空格分组：fused=True 仅找连续晶体，否则找最大粘连组。"""
        seen: set[Position] = set()
        result: list[list[Position]] = []
        for pos in cells:
            if pos in seen or (fused and cells[pos][0] != "c"):
                continue
            queue, group = [pos], []
            seen.add(pos)
            while queue:
                z, q = queue.pop()
                group.append((z, q))
                if cells[z, q] == PIN:
                    continue
                for nq in ((q - 1) % self.quadrants, (q + 1) % self.quadrants):
                    np = (z, nq)
                    if np in cells and np not in seen and cells[np] != PIN:
                        if not fused or cells[np][0] == "c":
                            seen.add(np); queue.append(np)
                if cells[z, q][0] == "c":
                    for nz in (z - 1, z + 1):
                        np = (nz, q)
                        if (np in cells and np not in seen
                                and cells[np][0] == "c"):
                            seen.add(np); queue.append(np)
            result.append(sorted(group))
        return result
```

## 2. 一切重力皆同源：单次物理结算 $F$

> **游戏直觉：** 切刀、顶针、堆叠、结晶、交换这五种机器看起来各有各的古怪，但只要分清**先切谁/先顶谁**和**之后有没有触发重力**，剩下的物理过程永远是同一个函数 `collapse()`。

玩家在游戏里观察到的“悬空块掉下来、晶体一动就碎、落稳后和邻居重新粘在一起”，在程序里严格分为四步执行（合称一次结算算子 $F$）：

1. **找稳态组（不动集）**：先标记第 `z0` 层触地的最大粘连组为“已支撑”，再沿着支撑边（上格把下格当作垫脚石）向上传播；同时能相互抵住的特殊稳态环也保住不动。这一轮**直接用反向支撑队列扫完**，就能分出谁固定、谁悬空。
2. **晶体随动即碎**：只要一个粘连组整体失去了地基支撑、开始向下滑动，该组里面含有的**全部 `C`（晶体）瞬间碎裂消失**；同组里幸存下来的普通角 `N` 和本来孤立的顶针 `P` 拆成互不粘连的单片（`N` 按同层连通保持，晶体则已删除）。
3. **垂直下落填位**：每根独立下落的碎片在自己所在的列里向下找落点（不会穿过比它低、原本就没动的固定格，也不会互相穿透）。
4. **落地合组**：停稳后按新位置重新计算最大粘连组。

```shapegrid
caption: 一次重力结算 $F$ 的完整四步：右侧悬空粘连组整体无支撑并碎晶，剩余两枚普通角沿 $q_3$ 落至地面并重新稳定
title: 原图形（右环整体悬空）
cols: q0 q1 q2 q3
z2: .  .  C! N!
z1: N  .  C! N!
z0: N  .  .  .
note: q0 两格接地；右半环下方全空
===> ① 碎晶并拆片
title: 晶体碎裂，普通格自由下落
cols: q0 q1 q2 q3
z2: .  .  ×  N
z1: N  .  ×  N
z0: N  .  .  .
note: C 变 × 消失，q3 两格 N 下坠
===> ② 落稳重写
title: F(X) 最终稳态输出
cols: q0 q1 q2 q3
z2: .  .  .  .
z1: N  .  .  N
z0: N  .  .  N
note: 右柱落回 z0–z1 后全部静止
```

在代码层，切刀、结晶、堆叠和顶针都只是“准备工作 +（可选的）调用 `collapse`”：

```python
# 文件：shapez2_tmam/synthesis/physics.py
def collapse(
    self, cells: dict[Position, str], *, fused: tuple[Position, ...] = ()
) -> dict[Position, str]:
    """全物理单次结算 F：先删 fused，再拆失稳组并碎晶、重力下落、写回。"""
    work = {pos: cell for pos, cell in cells.items() if pos not in fused}
    groups = self.groups(work)
    stationary = self.stationary(work, groups)
    moving: dict[Position, str] = {}
    for g in groups:
        if g not in stationary:
            for pos in g:
                cell = work.pop(pos)
                if cell[0] != "c":
                    moving[pos] = cell
    # 按列从低到高把下落块放回空位，遇到固定块或已落块即停
    ...
    return work
```

五种游戏操作在 `physics.py` 中的精确对应如下表所示：

| 操作 | 游戏里的预处理 | 触发重力的时机与特殊效果 |
|---|---|---|
| 旋转 `Rotate` | 把所有格按象限循环移位 | **无重力**，几何关系严格不变 |
| 结晶 `Crystal` | 给 `z0` 整圈或空腔注晶 | 自身不引发坍塌（只把部分空位、针变为晶体） |
| 切半 `Cut` | 沿选定切缝切掉弃半边；**跨缝连接的晶体整串同时碎裂** | 只对保留下来的那半边执行一次 $F$ |
| 堆叠 `Stack` | 把上料置于高出下料上方的位置合并 | 先删第 $H$ 层以上的上料超高格，再执行一次 $F$ |
| 顶针 `Pin` | 整体抬高 $1$ 层；**旧顶层落进删除线的晶体按跨层融晶串整串碎裂**；底层补 `P` | 先移除顶层碎裂分支，再对其余格执行一次 $F$ |
| 交换 `Swap` | 分别切取两份输入的前半边与后半边 | **分别结算两次半边**，然后直接拼合，**拼合后不再执行重力！** |

记住 `Swap` 的特性：**拼合那一瞬间游戏不结算**！这正是全系列绝大多数反常黑科技的源头。

## 3. 两种世界：接地稳态与无针互撑环

> **游戏直觉：** 正常建筑都像搭积木，一格压一格通到地面；但如果用“对顶横梁”卡在半空，游戏居然也能不让它掉下来——求解器的第一件事就是把这两种稳定彻底区分开。

把稳定图形里的“粘连组之间的上下压靠关系”画成一张有向图（上组 $\to$ 下挡组），整个图形的支撑结构必然属于以下三类之一：

| 类别 | 玩家视觉特征 | 支撑图结构 | 典型代表 |
|---|---|---|---|
| **$\mathcal{G}$（完全接地）** | 每一块积木顺着下压链条都能一直摸到 `z0` 地面 | 有向支撑图**无环** | 一切普通搭积木、普通单柱、常见结晶件 |
| **$\mathcal{K} \setminus \mathcal{G}$（含针稳态环）** | 有一小圈粘连块卡成互相顶住的循环，但圆环至少经过顶针 `P` 提供的支撑链或从地面/顶针发出支撑 | 每个末端强连通分量都是单点接地，或包含**顶针节点**的环 | 两列或宽半面里的带针互相咬合卡榫 |
| **非 $\mathcal{K}$（无针环 / 悬空大块）** | 仅靠 `N` 和 `C` 就绕出了“A 撑 B、B 撑 C、C 撑回 A”的纯材质锁扣环，或者整体悬空 | 存在完全不含针的有向支撑环，或悬空无支撑 | 6 分 5 层的悬空无针环 $H_3$、交换拼出的 $V_3$（详见理论 IV） |

下面给出一个简洁的程序判断：用队列沿着反向支撑边从地面（以及可选的顶针种子）向上扩，谁能全图遍历到，谁就属于 $\mathcal{K}$（或 $\mathcal{G}$）：

```python
# 文件：shapez2_tmam/synthesis/support.py
def in_support_class(rules: Rules, target: Shape, *, grounded: bool = False):
    """判定目标图形是否属于 K 类（grounded=True 时严格判 G 类）。"""
    cells = rules.cells(target)
    if any(
        cell == PIN and z and (z - 1, q) not in cells
        for (z, q), cell in cells.items()
    ):
        return False
    seeds = {
        pos for pos, c in cells.items()
        if pos[0] == 0 or (not grounded and c == PIN)
    }
    seen, queue, n = set(seeds), deque(seeds), rules.quadrants
    while queue:
        z, q = queue.popleft()
        nexts = [(z + 1, q)]
        if cells[z, q] != PIN:
            nexts.extend(
                (z, nq) for nq in ((q - 1) % n, (q + 1) % n)
                if cells.get((z, nq), PIN) != PIN
            )
        if cells[z, q][0] == "c" and cells.get((z - 1, q), PIN)[0] == "c":
            nexts.append((z - 1, q))
        for pos in nexts:
            if pos in cells and pos not in seen:
                seen.add(pos); queue.append(pos)
    return len(seen) == len(cells)
```

在“把两块本来无环稳态的东西做合并或切分”时，为什么很多地方永远稳定？

**定理 1.1（无环与仅含针环的一次稳定化）。** 若一个图形在重力结算前的支撑有向图不存在无针有向环（允许含针环），则对它做一次单次结算 $F(X)$ 后必进入稳态类 $\mathcal{K}$（若完全无环则进入接地类 $\mathcal{G}$），且再次结算纹丝不动：$F(F(X)) = F(X)$。

**证明。** 结算中保持静止的固定组之间若无无针环，沿支撑边向下追溯必停在地面或含针环。所有下落失去晶体的移动单格或单针停稳在地面、固定组或已落稳格上，层级严格递减地接进上述支点。结尾新合组收缩非针边而不吞并独立针节点，因此输出仍保留合法支撑链并稳定。证毕。

## 4. 四条列内铁律：不用搜全图，先看单列就能否掉一多半

> **游戏直觉：** 哪怕游戏里有千变万化的横向搭桥，单一列（同一象限方向上从底到顶那几个格子）有些结构天生违背物理常识，一眼就能判死刑。

任何合法可制作的图形（不论几象限、几层），`z0` 层不能全空（除非整图为空），且对**每一列单独抽出**时，必须同时满足四条**列规则（规则 A）**：

1. **高空不能坐空针**：`z > 0` 的 `P` 正下方一格不能是空的（浮空针必然在重力里掉到底）。
2. **外侧针上不长晶**：在离开 `z0` 开始的连续针前缀之后，如果上面还出现过一根 `P`，那根外针再往上绝不能出现晶体 `C`（晶体只能由结晶机从地面/底层连续撑上去或同柱送上去，不能从独立悬浮针上方凭空生出）。
3. **跨空槽的晶体脚下必须踩着普通角**：如果一颗 `C` 正下方是空的，顺着这列往下找第一个非空格，它必须是普通角 `N`（绝不能是空的、也不能是另一颗 `C` 或 `P`）。
4. **上下两颗隔空晶体之间必须有双普通角搭桥**：如果同一列下面有晶体 $C_1$、上面隔了空洞又有一颗晶体 $C_2$，那么 $C_1$ 正上方紧挨着的那一格必须非空，且两者之间至少间隔着两枚普通角 `N`（否则历史加工时无法把它们在同列隔开而不融晶/不塌）。

这四条检查直接写成不依赖象限数的静态列检查函数 `CornerBuilder.admissible`：

```python
# 文件：shapez2_tmam/synthesis/corners.py
@staticmethod
def admissible(cells: tuple[str, ...]) -> bool:
    """检查针前缀、晶体间隙及普通桥接四条列内必要条件。"""
    prefix, outside_pin, below = True, False, EMPTY
    lower, ordinary, gap = -1, 0, False
    for z, cell in enumerate(cells):
        if cell == PIN:
            if z and cells[z - 1] == EMPTY:
                return False
            outside_pin |= not prefix
        else:
            prefix = False
        if cell[0] == "c":
            if outside_pin:
                return False
            if z and cells[z - 1] == EMPTY and (
                below in (EMPTY, PIN) or below[0] == "c"
            ):
                return False
            if lower >= 0 and gap and (
                ordinary < 2 or cells[lower + 1] == EMPTY
            ):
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

```shapegrid
caption: 规则 A 排除的三种典型非法单列（无论其余列怎么填，这三列永远不可能合法做出来）
title: 浮空针（违 1）
z2: .
z1: P!
z0: .
note: 必下坠
---
title: 外针上长晶（违 2）
z3: C!
z2: P
z1: N
z0: N
note: P 上无晶源
---
title: 同列双晶缺双 N（违 4）
z3: C!
z2: .
z1: N
z0: C
note: 两晶间 N 不足两枚
```

## 5. 为什么 4 分象限（方形图形）永远不会陷入无针环？

> **游戏直觉：** 方形图形总共才 $4$ 根柱子转成一圈！想靠纯普通角/晶体搭出“不用顶针也能在半空中相互锁住的无针闭环”，空间实在太挤——只要同层相邻，至少会贴到同一条半圈上被直接融进低层或卡住。

对标准游戏里的方形图形（$n=4$），有一个非常强力的结构保证：**无论制作高度设成 $4$ 层、$5$ 层还是 $100$ 层，所有合法能做出来的图形统统落在含针稳态类 $\mathcal{K}$ 内**！这是下一篇（理论 II）能够完全抛弃大型查询目录、只凭局部规则求解方形图形的理论基石。

**定理 1.2（任意高度四象限的支撑闭包 $\mathcal{R}(4, H) \subseteq \mathcal{K}$）。** 对任意制造高度上限 $H$，四象限所有可制造图形永远不含无针有向环，均属于 $\mathcal{K}$。

**证明。** 沿着制造树归纳：基础料、结晶与两列真实半切（不同非针组高度区间在两列内互不相交）均自然在 $\mathcal{K}$ 内，堆叠与旋转又严格保持 $\mathcal{K}$。唯一可能打破局面的，是在四列环上执行一次顶针：设想某次顶针后第一次出现了脱离 $\mathcal{K}$ 的固定组，其末端强连通分量必然构成无针环。然而在仅有 $4$ 列的小圆环上，无针环引理保证某一层必然存在包含保留晶体的“全覆盖屏障”（要么同层两颗保留晶的闭邻域封死整行，要么一根保留晶与三格以上普通条封锁横面），该屏障自从形成以来便一路随晶体向上抬升，死死护住更低层晶体不被删光，使原支点自始至终保持接通地面或顶针，矛盾。证毕。

这一规律在 $6$ 分象限和更宽世界会彻底改写：从 $n=6, H=5$ 开始，“无针悬空互撑环”正式登场（理论 IV），而在更宽的 $8$ 象限甚至能把本来稳定的图形切得自己塌下来（理论 V）。下一篇我们先一口气彻底解决所有人最常玩的方形（$4$ 分象限）全部高度问题。

## 文献来源与参考卷索引

| 本文范围 | 主题内容 | 完整参考证明卷定位 |
|---|---|---|
| 第 1–2 节 | 参数化物理规则、最大粘连组、`collapse` 单次结算算子 | [卷 01 `s01-02`](../../proofs/01-foundations.md#s01-02)、[`s01-09`](../../proofs/01-foundations.md#s01-09)、[`s01-12`](../../proofs/01-foundations.md#s01-12) |
| 第 3 节 | 无环支撑图一次稳定化与含针闭环扩张 | [卷 01 `s01-20`](../../proofs/01-foundations.md#s01-20) |
| 第 4 节 | 四条列内不变量（规则 A）与晶间隔断约束 | [卷 01 `s01-01`](../../proofs/01-foundations.md#s01-01)、[卷 09 `s09-02`](../../proofs/09-sources.md#s09-02-h1) |
| 第 5 节 | 四象限任意高度四列环融合屏障与 $\mathcal{R}(4,H)\subseteq\mathcal{K}$ | [01-05 四列环的融合屏障](../../proofs/01-foundations.md#s01-05-h3)、[01-06 历史支撑与制造树归纳](../../proofs/01-foundations.md#s01-06) |
