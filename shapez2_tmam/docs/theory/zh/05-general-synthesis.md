# TMAM 理论 V：任意象限与任意层总纲：全景地图与通用框架

**摘要。** 彻底攻克 $4$ 象限和 $6$ 象限之后，当游戏地图继续拓宽到 $8, 10, 12$ 象限、奇数象限，或高度上限任意拔高时，原有规律到底在哪一层、哪一列最先失效？本文还原从局部经验走向全局框架的探索思路：先逐项戳破“切一半总该稳定吧”和“堆叠总能拆成单层基础料吧”两个习以为常的假象，精确锁定**四大相变时代**（含 `10q6l` 最小真实半切失稳见证）；再阐明 $n=2$ 与所有奇数象限的原位不等分制造法则；随后证明对任意尺寸都成立的 $O(n H)$ 线性尾部长度界与全触地消尾针定理；最后剖析 `HalfCatalog` 源码，展示“保留切前原输入 + 联合上料闭包”如何统一高宽世界。

**关键词：** 任意象限；任意高度；发现路线；相变地图；半切失稳；奇数不等分；$O(n H)$ 尾部界；`HalfCatalog`

## 怎么测出整张游戏物理的“边界悬崖”？

> **游戏直觉：** 从四象限升到六象限五层，我们刚见识过“两半拼起来 (`Swap`) 会悬空塌掉”。很自然会追问：**那如果只切一半 (`Cut`) 呢？切完剩下的那半边难道也会自己当场塌掉吗？**

顺着这条好奇心一路向高维做极限压力测试，我们竟精准摸清了整个 $(n, H)$ 宇宙里仅有的一道道悬崖分界：

```flow
caption: 探索任意 (n, H) 全局边界的思考与发现路径
start: 追问：脱离 4q / 6q 之后，究竟会在哪几条边界上发生物理突变？
down: 第 1 次测试：只把高度升到 5 层，无论圆环多宽单侧半切 Cut 会塌吗？
check: 对任意宽度，H <= 5 时半切 Cut 内落下的高格能越过桥区合并出整体悬空吗？
branch:
  ok: H <= 5 恒稳定！ | 跨列隔断使每段半切依然自行站稳
  fail: H >= 6 且保留半宽 w >= 5：真塌了！ | 10q6l 最小半切失稳：切掉一刀自己原地垮塌
endbranch
down: 第 2 次测试：能不能给任意宽高建立有限统一下界与通用底座？
step: O(nH) 尾部线性界 + HalfCatalog 联合闭包 | 步数不爆炸，跨切半形按原输入登记避免多余重力
```

把全部试验与严格证明汇总成一张玩家可读的全景相变表：

| 规格区间 | 整图与 `Swap` 表现 | 单侧真实半切 `Cut` | 求解器应对策略 |
|---|---|---|---|
| **$n \le 4$ 任意 $H$**，或 **$H \le 4$ 任意 $n$** | 所有输出永远在 $\mathcal{K}$ 内，绝对不塌 | 恒稳定 | 末端 `Stack` 无损拆成单层基础料 |
| **$H = 5$，任意 $n$** | 两侧皆有 $\ge 3$ 列时可 `Swap` 拼出失稳态 | **任意宽度恒稳定** | 半形各自安稳做好再拼接，拼完判稳即可 |
| **任意 $H$，保留半宽 $w \le 4$** | 可有失稳 `Swap` 与复杂高堆叠（如 `8q8l`） | **恒稳定** | 4 列及以内切出口安全无塌陷风险 |
| **$H \ge 6$ 且保留半宽 $w \ge 5$** | 可有失稳 `Swap`、失稳重结算与多轮级联 | **可原地塌陷！** | `Cut` 之后那半边就会触发重结算，须追踪切前输入 |

### 1.1 最小半切失稳现场：`10q6l`（十象限六层）的一刀坍塌

为什么偏偏是 $w=5, H=6$ 才第一次让单切一刀把保留侧切塌？看下面这张彩图就全明白了——在前五列 `q0..q4` 里靠外框与内圈小心咬合平衡的建筑，只因对侧 `q5` 顶着一颗借来的小晶帽 `(z5, q4)`；一刀切走 `q5` 后，`z5-q4` 碎掉，失去拉手的普通角 `(z5, q3)` 直接跌进中层 `z3`，把原本彼此分开的两套环瞬间焊成一整团底部全悬的废环！

```shapegrid
caption: 最小半切失稳见证（10q6l）：切掉独立右柱 q5 时跨缝碎去 (z5,q4) 晶体，原本靠它牵住的 (z5,q3) 普通角直坠两层到 z3 并把内外圈焊成 z1 全空失稳大环
title: 切前稳定输入（q0..q4 + q5 柱）
badge: ok 切前全图稳固
cols: q0 q1 q2 q3 q4 | q5
z5: .  .  .  N  C! | C
z4: C  N  N  .  N  | N
z3: C  .  N  .  C  | N
z2: C  N  N  N  C  | N
z1: .  .  .  .  .  | N
z0: N  .  .  .  N  | N
note: z4-q4 普通角保住 q4 晶脊；只缺 z5-q4 即可落格
===> 沿 ┆ 切走右柱 q5 并结算
title: Cut 输出（保留侧当场失稳！）
badge: fail F(Cut) != Cut
cols: q0 q1 q2 q3 q4
z5: .  .  .  .  ×
z4: C  N  N  .  N
z3: C  .  N  N! C
z2: C  N  N  N  C
z1: .  .  .  .  .
z0: N  .  .  .  N
note: (z3,q3) 落定焊牢内外圈，z1 全空原地塌陷
```

## 小宽度与奇数象限：不用“对半均分”，照样原位拼接

> **游戏直觉：** 游戏不止有偶数切刀！面对 `3, 5, 7, 9` 这些**奇数象限**时，切刀会按 `PartCount // 2` 劈出“少一列的短边”和“多一列的长边”。怎么用不对称的两把半切把图形稳稳拼在一起？秘诀在于：**两把朝向相反的长半边恰会在中间重合出唯一一列**！

```shapegrid
caption: 奇数象限（以五象限 n=5 为例）的“双长半面交出单列”原理：按原位置从两侧切出两个 3 列长半面，它们的重合部分精确只占目标那一列
title: 长半面 A（含 q0,q1,q2）
badge: info 短侧仅 q3,q4
cols: q0 q1 q2 | q3 q4
z1: N  .  .  | .  .
z0: N  N  N  | .  .
note: 左侧长 3 列半面
---
title: 长半面 B（含 q2,q3,q4）
badge: info 重合唯一列 q2
cols: q0 q1 | q2 q3 q4
z1: .  .  | .  .  .
z0: .  .  | N  N  N
note: 两长半面交集精确锁定单列，各独立柱轻松取出
```

各特殊与奇数象限的关键规律极清晰：
- **两象限（$n=2, H\ge 2$）**：每半只有 $1$ 列，永远在 $\mathcal{K}$ 类内；可制作性等价于稳定、规则 A，以及“截到全图最高晶层为止，每个非空列都是从 `z0` 连续向上的实心柱”。
- **三象限（$n=3$）**：任两列在三角环上直接相邻，无论多高均永远在 $\mathcal{K}$ 类且恒稳定。
- **五象限（$n=5$）**：哪怕 $H=5$ 时 $3$ 列长半边里已经能塞下五层无针环，但互补的 $2$ 列短半边永远属于 $\mathcal{K}$；只要长短两半通过 `Swap` 合体，短半边就会把长半边的环拉回地面或顶针路径——因此**五象限五层的整图与交换依然永远稳定**！
- **九象限（$n=9$）**：长半面第一次达到 $5$ 列宽度，因此从 `9q6l` 起首次出现与 `10q6l` 完全同源的不稳定长半切。

## 任意尺寸的通用尾巴长度：为什么步数不爆炸？

> **游戏直觉：** 当高度设为 $50$ 层甚至 $100$ 层时，最后交换之后还要执行一长串 `Pin` 和 `Stack`。人们最怕这种尾部步骤随高度指数爆炸。可事实上，只需追踪“材料顶高加上空洞折算的势能”，一步步加起来最多也就走大约 $3 n H$ 步！

**定理 3.1（任意 $(n, H)$ 含晶目标的 $O(n H)$ 线性尾部上界）。** 设任意 $n$ 象限 $H$ 层合法含晶目标 $T$ 中最低晶体位于第 $h$ 层。回溯至最后一个 `Cut / Swap / Crystal` 或基础料起点 $A$，消去恒等堆叠和冗余旋转后，尾部总 `Pin` 次数 $p$、有效 `Stack` 次数 $s$ 及总步数 $L = p + s$ 满足：

$$
p \le h, \qquad s \le \theta(T) - \theta(A) + (n - 1) p, \qquad L = p + s \le n(3H - 1),
$$

其中每次有效 `Stack` 使列总势能 $\theta$ 至少涨 $1$，每次 `Pin` 使增强势能 $\Omega = \theta + n \cdot (\text{已用 Pin 数})$ 至少严格涨 $1$。例如对 `6q5l` 主干至多 $84$ 步，对 `8q8l` 至多 $184$ 步。

更进一步，下面这条化简定理把“所有保留晶体本来全都在起点地面 `z0` 摸地”的图形统统解救出来，彻底省去末尾全部顶针：

```shapegrid
caption: 全触地原晶体消去尾针定理直观图：若尾部 p 次 Pin 后全部目标晶体均来自起点的地面 z0，完全可以在准备阶段把各根晶柱先各自顶起 p 层并交换，尾部零顶针搞定
title: 原思路：先合地基再尾部连顶 p 针
badge: warn 尾部多出 p 步 Pin
cols: q0 q1 | q2 q3
z2: C  N  | .  N
z1: P  N  | .  .
z0: P  P  | P  P
note: 两半换完再连做两次 Pin 送晶至 z2
===> 改用预制紧晶柱 + 零尾针直接拼合
title: 优化后：各自预顶好再直接 Swap
badge: ok 尾部零 Pin！
cols: q0 q1 | q2 q3
z2: C  .  | .  .
z1: P  .  | .  .
z0: P  .  | .  .
note: 先分别做出预升柱并 Swap，最后仅逐层 Stack 补齐 N/P
```

**定理 3.2（全触地原晶体零尾针化）。** 在任意 $(n, H)$ 下，若一条含 $p$ 次尾部 `Pin` 的路线中所有保留下来的目标晶体在起点均位于地面层 `z0`（尤其只要 $p \ge H - 1$ 必然成立），那么必存在一条**零尾部顶针**的新配方：把每条地面晶柱在半切准备阶段先各自执行 $p$ 次顶升并交换拼合，随后仅用基础单层堆叠按高度补回剩余普通角与顶针即可达成完全一致的目标。

## `HalfCatalog` 与通用半形—上料联合闭包

> **游戏直觉：** 在高宽区里，半形有时会自己切塌，或者拼缝之间借了一步外部重结算。为了“不漏任何真解、不错配任何一步重力”，程序里最聪明的设计就是：**账本里不记死“切完的半块结果”，而是直接登记“切之前那张完整输入图片 + 旋转角”，这样 `Swap` 时游戏引擎直接用原图过一遍分切，跟游戏机台丝毫不差！**

先通过下面这张闭环图看懂“通用联合不动点”怎么自己滚雪球发现全部可做半形，再细读 `HalfCatalog` 源码：

```flow
caption: 任意 (n, H) 下的“半形—上料联合不动点闭包”工作流
start: 初始种子：所有单层基础料 + 满圈结晶模板 | 用 HalfCatalog.add() 登记全部可切前输入原图
down: 循环迭代扩张直到状态库不再新增任何新半形
step: 1) 用 HalfCatalog.join(target) 取任意两份半形输入直接 Swap 拼成完整图
down: 沿完整图接上任意可追溯动作
check: 2) 对完整图接“保稳/重结算 Stack、Pin 或带跨缝删晶的新 Cut”，产生新配方？
branch:
  ok: 把新产出的 Cut/合法输入再喂回 HalfCatalog.add() | 优先保存步数最少、寄存器占用最低的配方
  step: 直到本轮再也生不出任何新半形为止（有限状态必停机） | 所得闭集合即完整覆盖该 (n,H) 的真实半形语言
endbranch
```

下面逐行阅读仓库里极其精炼的 `HalfCatalog` 实现，重点看它是如何巧用 `fronts` / `backs` 映射来跳过多余重力计算的：

```python
# 文件：shapez2_tmam/synthesis/half_catalog.py
class HalfCatalog:
    """按切后半形索引，但实值保存“切前完整配方”，免除 Swap 时多余重力结算。"""

    def add(self, recipe: Recipe) -> None:
        """将新造出的完整图按每个切向劈成前后两半，并分别更新最优前驱配方。"""
        rules = self.builder.rules
        half = rules.quadrants // 2
        for start in range(rules.quadrants):
            # 先把完整配方转到当前考察切向 start，切出前端与后端半形
            source = self.builder.apply("rotate", recipe, parameter=-start)
            front, back = rules.cut(source.result)
            # 后端半形统一旋回前一半坐标当作规范查询键，但存储仍留原输入 source
            back = rules.rotate(back, half) if back is not None else None
            for table, key in ((self.fronts, front), (self.backs, back)):
                prev = table.get(key)
                # 若尚未覆盖或新方案步数更短/占用寄存器更少，则覆盖更新
                cost_new = (source.step_count, source.register_count)
                if prev is None or cost_new < (
                    prev.step_count, prev.register_count
                ):
                    table[key] = source

    def join(self, target: Shape) -> Recipe | None:
        """从 target 投影出前后两半，选步数+寄存器总代价最小的 Swap 配方。"""
        rules = self.builder.rules
        half = rules.quadrants // 2
        best: tuple[Recipe, Recipe, int] | None = None
        best_cost = None
        for start in range(rules.quadrants):
            aligned = rules.rotate(target, -start)
            cells = rules.cells(aligned)
            # 拆出属于前半面与后半面的期望格子（后半减 half 还原标准键）
            front = rules.fold({p: c for p, c in cells.items() if p[1] < half})
            back = rules.fold({
                (z, q - half): c for (z, q), c in cells.items() if q >= half
            })
            first, second = self.fronts.get(front), self.backs.get(back)
            if first is None or second is None:
                continue
            slots = max(first.register_count, second.register_count) + (
                first.register_count == second.register_count
            )
            cost = (
                first.step_count + second.step_count + 1 + (aligned != target),
                slots,
            )
            if best_cost is None or cost < best_cost:
                best, best_cost = (first, second, start), cost
        if best is None:
            return None
        first, second, start = best
        # Swap 直接接收两份“切前原图”，完美模拟实机切拼过程！
        result = self.builder.apply("swap", first, second, parameter=0)
        return self.builder.apply("rotate", result, parameter=start)
```

**读懂这段代码：**
- 最核心的工程智慧藏在 `fronts[front] = source` 这一行：索引的键是切完后的结果 `front`，但存的却是切之前那份输入配方 `source`！因此等会儿 `join()` 调用 `apply("swap", first, second)` 时，刚好模拟机器切开并保留原输入半边的真实过程，绝对不会出现先切一遍再拼接导致物理语义走样的情况；
- 代价元组同时考虑操作步数与并行生产线需要的槽位数（`slots`），在多套做法都能造出同一个目标时自动挑出流水线最省机器的那个。

下一篇（理论 VI）正是利用这套全景地图与通用闭合框架，专门潜入正在激烈开拓的“无限宽度深水区”：看清一旦象限宽度不再受任何限制，四层、五层、六层分别还会涌现出哪些令人惊叹的全局规律！

## 文献来源与参考卷索引

| 本文范围 | 主题内容 | 完整参考证明卷定位 |
|---|---|---|
| 第 1 节 | $(n, H)$ 全景相变分界、`10q6l` 半切失稳及 `8q8l` 复杂堆叠 | [06-19 五列六层失稳边界](../../proofs/06-forced-words.md#s06-19-h6)、[06-19 五层真实半切恒稳定](../../proofs/06-forced-words.md#s06-19-h5-all-widths)、[01-03 任意层与象限](../../proofs/01-foundations.md#s01-03)、[01-04 支撑环](../../proofs/01-foundations.md#s01-04) |
| 第 2 节 | $n=1,2$、$H=1$ 与奇数象限原位不等分及五象限边界 | [03-05 两象限和单层](../../proofs/03-general-construction.md#s03-05)、[03-09 奇数与单象限](../../proofs/03-general-construction.md#s03-09) |
| 第 3 节 | 任意含晶目标 $O(n H)$ 线性尾部界与全触地零尾针消去 | [01-07 尾部长度与势能](../../proofs/01-foundations.md#s01-07)、[01-08 零尾针消去](../../proofs/01-foundations.md#s01-08) |
| 第 4 节 | `HalfCatalog` 原输入半形索引、精确上料摘要与联合不动点闭包 | [03-10 联合闭包](../../proofs/03-general-construction.md#s03-10)、[04-06 精确上料摘要](../../proofs/04-stacking.md#s04-06) |
