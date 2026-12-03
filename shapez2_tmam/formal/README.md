# TMAM 的 Lean 形式化

本包把 ShapezToolkit 的网格、单次重力结算和七种机器写成 Lean 4 定义。包固定使用 Lean 4.34.0，依赖工具链自带的 `Std`。定义依据为本仓库的 [physics.py](../synthesis/physics.py)、[support.py](../synthesis/support.py)、[corners.py](../synthesis/corners.py) 和[理论 I](../docs/theory/zh/01-model-and-stability.md)。奇数象限采用[理论 V 的整数分割模型](../docs/theory/zh/05-general-synthesis.md)，前侧有 $\lfloor n/2\rfloor$ 列，后侧保留其余列，交换沿原坐标拼合。`H = 1` 沿用顶层删除和按旧底层占位补针的同一规则。

从仓库根目录运行验收。脚本在 Windows 上把本机 elan 目录放到子进程的 `PATH` 首位，按依赖顺序构建并重新执行公理审计。

```powershell
$env:PYTHONUTF8 = '1'
.\.venv\Scripts\python.exe scripts/heavy_queue.py run --name formal-verify --timeout 300 -- .\.venv\Scripts\python.exe shapez2_tmam/formal/verify.py
```

## 当前证明范围

| 模块 | 内容 |
|---|---|
| [Core](TMAM/Core.lean) | 正象限、正高度配置，带标签网格、四态骨架、粘连边和融合边 |
| [Reach](TMAM/Reach.lean) | 有限可达性扫描与归纳路径等价，供粘连分组和支撑图共用。 |
| [Physics](TMAM/Physics.lean) | 最大静止组、粘连覆盖与分组互斥。结算保列、层号非升、同列严格保序，来源与落点双向唯一。保留晶体与静止格原位写回，移动块原有同层粘连随落点保留，正高度落点有实际下挡。 |
| [Machines](TMAM/Machines.lean) | 七种机器及归纳制造规则。结晶填满有效高度内的空格与针，堆叠保留晶体来自下料原位。任意指定列的地面单针均有制造证明。逐列接地且融合组均位于切缝同一侧时，切割恰为保留侧投影。 |
| [Erasure](TMAM/Erasure.lean) | 标签擦除与七种机器交换，带标签制造树可逐步投影为空间制造树。 |
| [Support](TMAM/Support.lean) | 定理 3.1 的一次结算稳定性。命题 3.2 的无晶制造充要条件。制造方向逐层放置普通粘连块和独立顶针，堆叠落点由低层既有下挡确定。 |
| [ColorLift](TMAM/ColorLift.lean) | 紧实多色图形可制造。先逐层制出带普通支架的目标列，再旋转并交换两份紧实半形。结合制造树反向赋标签，得到带标签与空间制造的双向等价。 |
| [RuleA](TMAM/RuleA.lean) | 定理 4.1 的四条逐列性质、与单列扫描器的等价，以及带标签和空间制造树的必要条件，适用于任意 $n,H\ge1$。`cpc_not_make` 由 A2 的触地针前缀排除。 |
| [FourClosure](TMAM/FourClosure.lean) | 引理 5.1 的四列融合屏障和定理 5.1 的四象限制造闭包。`four_closure_K`、`make_four_K` 分别覆盖空间格位和带标签图形，适用于任意正高度。 |
| [StackInverse](TMAM/StackInverse.lean) | 理论 II 定理 2.1。可控下料上的单层追加与保晶列前缀及新增组落点条件等价，适用于任意正宽度和高度。 |
| [TailNormal](TMAM/TailNormal.lean) | 四象限尾部标准形、接地前缀与三项针数深度界，例 2.1 及四层和五层尾针见证。 |
| [HalfFourFive](TMAM/HalfFourFive.lean) | 理论 II 定理 1.2、2.2。四象限镜像、任意高度的双角拼合、五层以内角构造与两列半形的空间及带标签制造充要条件。 |
| [PrefixClosure](TMAM/PrefixClosure.lean) | 保晶前缀保持规则 A。任意高度强制保晶前缀闭包及最小性，以及五层以内的零尾针切分充要判据。 |
| [Solver4](TMAM/Solver4.lean) | 四象限五层以内的可计算逆推、空间及带标签制造性判定，以及五层见证的单针排除。 |
| [PinBoundFourFive](TMAM/PinBoundFourFive.lean) | 四层、五层尾部顶针紧确界，预抬缩针与触发塔重放，以及 `solveFourFast` 的可靠性和完备性。 |
| [SupportedColumn](TMAM/SupportedColumn.lean) | 四象限任意高度的 D/E 列判据及制造定理：支柱交接、正规核心、弱下落、环下落和带证书的批量顶针，覆盖两侧普通支柱与任意合法标签。 |
| [HalfFourArb](TMAM/HalfFourArb.lean) | 任意高度两列半形的双候选判定、`HalfCB` 前像约化，以及降针和沿空带提升普通双格的结算等价。 |
| [HalfFourClosure](TMAM/HalfFourClosure.lean) | 同轴与跨轴切割闭包、制造树分解 `CBDecomp`、两列半形的空间及带标签制造充要判据，以及两侧普通支柱的 $S = B$。 |
| [Solver4Arb](TMAM/Solver4Arb.lean) | 任意高度的零尾针最小前缀判据、有限起点枚举与有界尾部逆推。给出完整求解等价和空间、带标签制造性判定。 |
| [SixFourClosure](TMAM/SixFourClosure.lean) | 证明六象限四层的半切、交换和顶针保持可控支撑，并沿制造树导出 `six_four_closure_K`。 |
| [SixFourHalf](TMAM/SixFourHalf.lean) | 六象限四层的合法单列可带双侧普通柱制造，涵盖底针前缀、晶下缺口和非晶尾部。两向剥离与双向失败域的三种构造均已证明，`six_four_half_sound` 从半形扫描的通过结果导出制造证明。 |
| [SixFourHalfEquiv](TMAM/SixFourHalfEquiv.lean) | 沿制造树排除任意朝向的两类三列禁形。给出六象限四层三列半形的空间、带标签制造充要判据和可判定性。 |
| [SixFourStrip](TMAM/SixFourStrip.lean) | 任意正跨度的标准反例条带均不可制造。八象限四列盲区满足规则 A 且稳定，两个三列窗口均避开禁形扫描。中层全空的条带在交换输出中必整段来自一个半切出口。 |
| [SixFourStripConstruction](TMAM/SixFourStripConstruction.lean) | 任意宽度条带的接地路径、普通顶带的追加、稳定窗口切割和稳定半形拼合。四列混合顶带见证的首根内列顶格为普通格，次根为晶体。 |
| [SixFourStripPeel](TMAM/SixFourStripPeel.lean) | 任意宽度的单列支撑、左右剥离归纳和普通顶带构造。用跨缝地晶触发删去 `·NC·` 列的临时地晶，保留上层晶体。 |
| [SixFourStripBranches](TMAM/SixFourStripBranches.lean) | 带左右普通柱的含晶缺口供体、跨缝删晶与整排下降。右端换成 `NNNC` 后，各级剥离后缀均接地，给出任意宽度下省去右端的区间补全。 |
| [SixFourStripAssemble](TMAM/SixFourStripAssemble.lean) | 任意宽度条带的内部支点、辅助顶晶切割与低带下降。`strip_four_sound` 汇合命题 4.1 的四条构造，`fixed_window_inadequate` 给出所有真子区间的同宽可制造补全。 |
| [SixFourSolver](TMAM/SixFourSolver.lean) | 一针见证、深度预算与零尾针排除。逆推沿三条切向检验起点，并按列筛选堆叠和顶针前驱。 |
| [SixFourRoots](TMAM/SixFourRoots.lean) | 根检查的旋转不变性与完备性、全地面来源的零针改写。统一一针界与逆推完备性归约到含顶层晶体的两针尾部。 |
| [SixFourTwoLow](TMAM/SixFourTwoLow.lean) | 两针尾部的低删晶分类。两针各删低晶时，从首针结算截取带晚删触发塔的可制造根，再重放第二针。 |
| [SixFourPinBound](TMAM/SixFourPinBound.lean) | 首针无低删晶时的一针重放。预抬升沿原根的接缝保持两半接地，并为删晶首针提供触发塔与地面到达引理。 |
| [SixFourShift](TMAM/SixFourShift.lean) | 四层低带的水平连通与顶针落点平移。移除提前放置的普通格后，保留格的支撑路径和堆叠追加证书仍成立。 |
| [SixFourOneSlot](TMAM/SixFourOneSlot.lean) | 在第二针无低删晶时构造预抬升根并重放尾部，完成 `6q4l` 的紧确一针界、空间与标签求解等价及判定器。 |
| [SixFiveWitness](TMAM/SixFiveWitness.lean) | `6q5l` 水平镜像、晶脊供体和越界见证。$H_3$ 可制造且稳定，但超出 $\mathcal K$。同向交换得到的 $V_3$ 可制造且失稳。 |
| [SixFiveSkeleton](TMAM/SixFiveSkeleton.lean) | 稳定合法半形超出 $\mathcal K$ 时的骨架分类。中列和对侧列的合法填法独立计数，取积与镜像得到 192 种。 |
| [SixFiveCorners](TMAM/SixFiveCorners.lean) | 中列和对侧列的角部供体。切割释放证书分别核验融合分量、断晶后粘连分量和落点，拼出定理 3.1 的全部 192 种半形。 |
| [SixFiveClosure](TMAM/SixFiveClosure.lean) | 排除六列环两层区域的无针支撑环，证明顶针输出属于 $\mathcal K$，并证明同向晶脊拼合可制造且失稳。该拼合结算后非空，属于 $\mathcal K$，晶体仅留在地面。 |
| [SixFiveStacking](TMAM/SixFiveStacking.lean) | 堆叠只依赖下料的一次结算结果。满足稳定不变量的下料可直接逐层追加，同向晶脊拼合则可先用纯晶体触发一次再追加。 |
| [Audit](TMAM/Audit.lean) | 已有定理的独立公理检查入口 |

L1a 已完成。理论 I 的无晶制造充要条件为 `crystal_free_spatialMake_iff`，适用于任意 $n,H\ge1$ 的无晶图形，右侧要求稳定且非空。`tight_constructible` 独立构造紧实带标签图形，`make_iff_spatialMake` 据此推出任意合法标签目标的可制造性等价。

L1 已完成，覆盖理论 I 的全部主定理。L1b 以 `spatialMake_implies_A`、`make_implies_A` 完成定理 4.1，以 `four_ring_fusion_barrier` 完成引理 5.1，以 `four_closure_K`、`make_four_K` 完成定理 5.1。

四象限闭包沿制造树提取四类起点及堆叠、顶针、旋转尾部。切割和交换起点从相邻两列半形提取截顶站点证书，结晶起点沿单列取证，基础料不含待追踪的晶体。存活双晶屏障保护起点证书沿尾部传递。若屏障层及以上每层至多一颗晶体，则沿当前屏障晶体向上找到连续晶柱顶端，直接构造该高度以下的支撑证书。两种证书均能接回顶针结算前的静止组，从而排除首次离开 $\mathcal{K}$。参见[卷 01 的制造史证明](../docs/proofs/01-foundations.md#s01-06)。

`four_pin_K_counterexample` 给出仅凭 $\mathcal{K}$ 假设时的 `4q7l` 顶针反例。该输入靠一条独立晶脊通向支撑针，顶针抬升后删去晶脊，原有悬空环仍保留。`four_pin_counterexample_not_make` 用 A3 排除该输入的可制造性。

[理论 II](../docs/theory/zh/02-four-quadrants.md) 的 `stackAppend_iff_appendable` 将堆叠逆推化为逐列前缀和新增组下挡条件。充分性从地面向上构造单层上料，每个新增组至少有一个落脚点，且同列旧格均低于新增格。追加关系保持可制造性和可控性，并在可控下料上对旋转等变。

`tailForm_pin_le_crystal` 逐次回溯保留晶体，给出尾针数不超过该晶体层号。例 2.1 的 `ex21_grounded` 与 `ex21_in_K_and_A` 覆盖所有 $H\ge3$。

`RootFamily` 用 `swap spatial h1 (rotate h2 2) .front` 拼接互补半形。`four_swap_rootFamily` 覆盖两个出口和仅一侧非空的情形。`collapse_rotate` 按材料的来源层归纳，对应静止组、同层移动组及其阻挡格。`rotate_pin` 另用融合组触顶的旋转等变性。`spatialMake_four_tailForm` 据此得到双向标准形。

`tailForm_pin_le_column_cap` 追踪保留晶体下方的普通格来源。计数达到上限时，低部由普通格和顶针填满。`pin_clock_prefix_grounded` 给出第 0 层至尾针计数层的无晶接地前缀。若尾针数达到最高晶体层，`four_tailForm_bound_top` 用互补半形重建保留晶柱，再逐层追加其余格位，得到零尾针路线。`four_tailForm_depth_bound` 汇总理论 II 定理 3.2 的三项深度界 $b(T)$。参见[卷 01 的计数前缀证明](../docs/proofs/01-foundations.md#s01-08)。

`spatialMake_four_last_append` 分离末次顶针与之后的追加段。它只合并末次顶针之后的旋转。`ex21_strict_gap` 由此证明例 2.1 在任意 $H\ge3$ 下属于 $\mathcal{K}\cap\mathcal{A}$ 且不可制造。`witness4l_make`、`witness5l_make` 分别在内核重放一针与两针制造树。两个零针排除定理逐列枚举保晶前缀，检查新增组下挡与两半可控性。

理论 II 的 `four_half_make_iff_le5` 刻画四象限前半面上非空且至多五层的目标。必要性来自四象限支撑闭包和规则 A。充分性分别构造两个主列与各自朝外的无晶助手，再通过旋转、交换和切割拼合。单列配方按晶体下空隙的落点分支，分别使用辅助晶体或一次顶针释放；内核重放并检查全部符合规则 A 的非空列。`four_suspended_columns_le5` 给出悬空落点的精确清单，四层一列、五层八列，更低高度为空。`make_four_half_iff_le5` 将同一判据提升到带标签目标。

`columnPrefix_preserves_A` 将规则 A 传给保晶前缀。`zeroPin_iff_splitFeasible_le5` 将五层以内的含晶零针路线归结为两种切向下的稳定半形与可追加差额。`minimalStart_sound` 与 `minimalStart_minimal` 证明定理 3.1 的任意高度闭包。没有目标下挡的差额组必须整体保留。不稳定半形中，缺少直接组外下挡的组只能从截断较低的一列补入支撑，故最低支撑见证属于每个可行扩展。每次增长都提高四列截断高度之和，至多经历 $4H$ 次增长。`zeroPin_iff_minimalStart_le5` 将两条切向的闭包接入五层以内的含晶零针判定。

`solveFour_iff_spatialMake_le5` 证明定理 2.4 的有限判定部分。算法按 `tailDepthBound` 逆推，逐步反查保晶堆叠前缀和实际顶针逆像。`decidableSpatialMake_four_le5` 与 `decidableMake_four_le5` 给出空间与带标签的可计算判定。`witness5l_no_one_pin` 通过来源保序、截高和两切向支撑反证排除单针制造树。

`four_tail_low_support_closed` 给出低带的自足支撑。在经历 $i$ 次尾针后，第 $0$ 层至第 $i+1$ 层的晶体下方同列无空格。若下一针未删除低带晶体，抬升后的既有格原位保留，空格可接收从上方进入的普通格或针。`pin_stage_low_arrivals_stackAppend` 把这些新落点转成逐层堆叠证书。

`four_low_deletion_local` 将低删晶掩码表示为低带内与对列晶体的融合分量，其中有晶体的层只有 $i$ 与 $i+1$。`four_pin_tower_eq_low_collapse` 把对列触发塔的输出化为原重力输入的低带截断再结算。删晶时，`tailForm_pin_preserves_low_crystal_column` 保证未删低晶及其下挡原位抬升，`tailForm_pin_clock_cells_fixed` 保证计数层以下及该层的普通格和针原位抬升，`four_low_deletion_top_ordinary_fixed` 保证低带顶行的普通格由保留晶体托住。`settlement_pin_above_one_gap` 给出单格缺口上方顶针的精确下降距离。

`four_pin_tower_low_appendable` 比较塔替换前后的重力落点。所有低带来源格在两次结算中落点相同，额外格位来自高带的普通格和针。结算的同列保序给出保晶前缀，移动组的下挡给出逐层堆叠条件。塔替换输出中的晶体经各自紧实列接地，其他静止组和下落针经下挡接地。`four_pin_tower_low_stackAppend` 据此将该差额转换成 `StackAppend`。

`four_prelift_first_stage` 从首针前的零针尾部证书提取稳定切分，给出预抬低带的零针制造证书。构造将原地面材料抬高一层，在下方补针，并允许在对列晶体上加设触发塔。`four_first_stage_prelift_crystals` 从保留晶体和删低时隙反推首针前的晶体格位，为保留列和触发塔提供基座。

`appendableDelta_truncate` 保留统一截高下的堆叠证书。被追加的每个无晶粘连组位于同一层，高度截断同时保留该组及其下挡。`appendableDelta_replace_idle_column` 允许两端共用一根替换柱，前提是原列没有待追加格，且原有非空格仍有对应占位。`four_tail_replay_no_delete_step` 与 `four_tail_replay_delete_step` 分别衔接无删低的实际顶针和触发塔删低的实际顶针，并恢复原轨迹后续堆叠的低带。`four_tail_replay_complete_prefix` 为保晶前缀补齐终点上部。

`appendableDelta_prelift` 将原起点缺少的第 1 行无晶格移到预抬图的第 2 行追加。`four_prelift_full_first_stage` 接上这段堆叠并反旋转，得到完整预抬图的零针尾部。若全轨迹无低部删晶，`four_low_source_reduce_without_low_deletion` 省去第 0 针，逐段重放其余操作并恢复终点。

`appendableDelta_withOppositeTower` 在对列低部无空格时保留共用触发塔。`pin_eq_input_below_top` 给出未触顶受控图形的逐格抬升公式。`four_low_source_reduce_second_slot_deletion` 和 `four_low_source_reduce_third_slot_deletion` 分别重放删晶发生于第 1、2 号时隙的轨迹。与全程无低删晶的情形合并后，`four_low_source_reduce_of_clean_first` 统一处理首针无低部删晶的四层、五层低来源尾部。

`four_first_deletion_new_floor` 处理保留删低首针的轨迹。旧地面为空而下一阶段地面非空时，新触地格为无晶格，且该列旧第 1 层也为空。若旧第 1 层是普通格，它会原位抬升至第 2 层。同列保序与保晶前缀排除其下插入地面格。

`four_prelift_tower_deletion` 证明上移低带后，触顶晶塔删除的格位与原删晶掩码逐格对应。`four_prelift_deleting_first` 证明带预置地面的首针结算等于原触发塔结算上移一层。地面及其上一层原位固定，抬升的普通格与保留晶体共享支撑，缺一格下挡的针按原落差下降。`appendableDelta_raiseWithFloor` 平移追加证书，`four_replay_skip_clean_second` 补入随后时隙的落块并省去第 1 号针。

`four_low_source_reduce_pin` 合并两种时序并恢复终点。理论 II 定理 1.3 由 `four_4l_tail_pin_exact` 给出，四层最坏目标恰需一针。定理 2.3 由 `four_5l_tail_pin_exact` 给出，五层最坏目标恰需两针，第 4 层无晶时至多一针。`solveFourFast_iff_spatialMake_4l` 和 `solveFourFast_iff_spatialMake_5l` 将紧确界和晶体高度界接入限针逆推，给出可计算判定。

`four_first_pin_can_delete_prelift_base` 给出一条合法四层两针轨迹。首针删除对列第 1 层晶体并得到 `witness4l`，第二针无低删晶，保留列第 3 层最终有晶。首针后的低带就是 `witness4l`，其零针尾部已被排除。若预抬起点仍复制该对列晶体，`prelift_deleted_crystal_blocks_append` 也直接排除从该起点纯堆叠到首针后低带。该回放需要改变中间对齐目标或保留删晶操作。

`four_low_delete_free_slot_can_receive_high_ordinary` 核验一条两针制造树。首针触顶删除对列的高晶塔，使第 2 层依附晶塔的普通格落到空地面。第二针抬起该普通格并新增底针。省略首针的重放须补入这枚普通格，即使原尾部的堆叠段为空。

## 合作研究笔记

本节引用 everain、悠木受及 `shapez2-lean` 合作者的 Markdown 说明。条目中的路径以合作仓库为根，供有权访问该仓库的读者定位。本包 Lean 源码独立编写。

### 上料行为的有限测试与批次组合

`FeedDAG` 先在空地面支撑语义下分析抬高的上料，抽出会下降的单层普通块和独立针，以共享列的先后关系记录依赖。悬空却静止的组最终会被截掉，仍须记录它们对上方块的遮挡。给定真实下料，先求其一次结算输出，再以这些列顶作为落点背景。

节点落点由最大值与加一递推。任意背景列高向量是各坐标单柱向量的逐列最大值。按列和出现次序对齐带完整标签的新增格，便可由空背景及每列高度 $1$ 到 $H$ 的纯针柱比较恢复任意背景的结果。全称行为比较的测试数从 $(H+1)^n$ 降为 $1+nH$。比较对象是相同背景上的新增格，完整输出还保留各自背景的一次结算结果。

冻结批次可用「带标签的可见新增格、饱和末端列高 $\min(H,h)$」作为组合接口。后批按末端高度续算，超高的精确层号与隐藏格标签可以丢弃。来源为 `Shapez2/Reduction/FeedDAG/README.md`、`Shapez2/Reduction/FeedDAG/Realization/BehaviorDecision.md` 和 `Shapez2/Reduction/Batch/README.md`。本仓库的对应起点是[理论 V 的精确上料分解](../docs/theory/zh/05-general-synthesis.md)。

### 稳定终点的失稳制造史

everain 的 `8q8l` 目标稳定可制造，但每棵合法制造树都有某个完整机器输出失稳。证明逆推的是 `ForbiddenShelf` 结构类，允许改写整棵制造树和更换上料。最后一次结算由堆叠可制纯晶上料触发。来源为 `Shapez2/Examples/Counterexamples/StableHistory.md`。

本仓库已有 [6q5l 的不稳定整图 $V_3$](../docs/theory/zh/04-six-quadrants-5l.md)和 [10q6l 的不稳定真实半切](../docs/theory/zh/05-general-synthesis.md)。这两类见证确定了失稳出口的来源。`8q8l` 提供更强的制造史约束，稳定目标也要容许失稳前驱。

### 堆叠包装与同余边界

- `4q8l` 有数学上可由网格提取的上料 DAG，其行为类在同一容量内没有可制造代表。排除量化任意合法上料树，固定给定下料即可区分。见 `Shapez2/Examples/Batch/FourPackaging/README.md`。
- `4q4l` 中两份可制作图形经交换取得的晶体侧挂件，可以超出连续接地支架与基础件堆叠正规形的行为代表范围。见 `Shapez2/Construction/GroundedBatch/README.md` 和 `doc/研究路线.md`。
- 合作仓库记号 `C` 表示普通格，`c` 表示晶体。`Cc` 与 `C.` 作为上料等价，将它们分别作为下料堆上 `.C` 得到 `Cc/.C` 与 `CC`，两结果上料行为不同。顶针也可区分行为等价的代表。冻结批次的组合只能使用已证明的行为接口，顶针和堆叠下端口仍需保留精确晶体位置。见 `Shapez2/Construction/GroundedBatch/README.md`、`Shapez2/Reduction/FeedDAG/README.md` 和 `doc/研究路线.md`。

### 精确图形共享与内核审计

`SharedPlan` 以带完整标签的精确图形作为共享键，导出只引用更早编号的配方 DAG。检查器按编号顺序计算每个节点，在表中保存已验证图形。交换出口进入调用参数，材料相同的不同合法历史可共用一个编号。重放的可靠性是「通过检查的输出可制造」，导出保证是「合法配方导出后仍精确重放」。来源为 `Shapez2/Production/Plans/README.md`。

合作工程以 `Std` 为依赖，显式执行 `#print axioms` 并审计输出。对这类证书，本包在构建后重新运行审计文件，白名单为 `propext`、`Classical.choice`、`Quot.sound`。来源为 `doc/开发指南.md` 和 `scripts/README.md`。

## 里程碑

| 阶段 | 目标 |
|---|---|
| L1a（完成） | 结算与机器不变量、支撑定理、紧实多色构造和标签提升。物理入口采用任意 $n,H\ge1$。 |
| L1b（完成） | 规则 A 的制造树归纳、`C–P–C` 排除、融合屏障与四象限闭包。 |
| L2a（完成） | 逆堆叠充要条件、四象限尾部标准形、接地前缀和深度界 $b(T)$，例 2.1 与四层、五层见证的制造及零针排除。 |
| L2b（完成） | 四象限四、五层标准半形充要判据及标签提升。 |
| L2c（完成） | 任意高度强制保晶前缀闭包及最小性、五层以内有限判定、五层两针见证的单针排除。 |
| L2d（完成） | 理论 II 定理 1.3、2.3。四层一针、五层两针的紧确尾部界，五层第 4 层无晶时的一针界，以及 `solveFourFast` 在四、五层的判定等价性。 |
| L2e-1（完成） | [02-11](../docs/proofs/02-four-quadrants.md#s02-11) 的四个原语、E 核心和两支 D 核心均已形式化。`supported_core_D_gaps_spatialMake` 用底块上提、提前弱落、一次批量顶针与逐格恢复构造双空位核心；`supportedColumn_spatialMake`、`supportedColumn_spatialMake_right` 和 `supportedColumn_make` 接通非晶尾部、两侧普通支柱与带标签制造。 |
| L2e-2a（完成） | [02-13](../docs/proofs/02-four-quadrants.md#s02-13) 的 `HalfCB` 约化消去移动晶体并整理尾针。在保晶前像中，同一静止组下方的 `NN` 双格解释全部条件 E 失败，逆提升恢复双列 B。`spatialF_liftOrdinaryPair_of_empty_band` 也覆盖尚未结算的前态，接通 [02-12](../docs/proofs/02-four-quadrants.md#s02-12) 的同轴保留分支。两种切向的闭包给出 `four_half_make_iff_arb`、标签提升和左右普通支柱的 $S = B$。 |
| L2e-2b（完成） | [02-14](../docs/proofs/02-four-quadrants.md#s02-14) 的半形判定在稳定的保晶尾部扩展下不变。`zeroPin_iff_minimalStart_arb` 给出任意高度的零尾针最小前缀充要条件。`solveFourArb_iff_spatialMake` 验证枚举前缀与有界前驱逆推的可靠性和完备性，并给出空间与标签制造性的 `Decidable`。 |
| L2（完成） | 理论 II 的四、五层紧确尾针界，以及任意正高度四象限的半形判据、强制保晶前缀与制造性判定。推论 3.3 形式化为 $\mathcal{C}(4,H) = \mathcal{R}(4,H)$ 对应的求解等价。 |
| L3a（完成） | [理论 III](../docs/theory/zh/03-six-quadrants-4l.md) 的三列半形判据与 §4 的任意跨度条带结果均已形式化。[FourLayerClosure](TMAM/FourLayerClosure.lean) 证明任意宽度的四层支撑闭包。[SixFourOneSlot](TMAM/SixFourOneSlot.lean) 合并首针干净、第二针干净及双低删晶三类归约，给出定理 3.1 的紧确一针界与定理 3.2 的求解等价。`solveSixFour` 的空间与标签判定均不依赖半形目录。 |
| L3b（主体完成） | [理论 IV](../docs/theory/zh/04-six-quadrants-5l.md) 全部核心数学定理均已无条件形式化：[SixFiveCorners](TMAM/SixFiveCorners.lean) 闭合定理 3.1（192 种非 $\mathcal{K}$ 骨架），[SixFiveCutStable](TMAM/SixFiveCutStable.lean) 闭合 [04-21](../docs/proofs/04-stacking.md#s04-21) 的一般切割稳定性、交换不变性与失稳充要刻画，[SixFiveTwoPinFinal](TMAM/SixFiveTwoPinFinal.lean) 闭合定理 4.2（无条件 `six_5l_tail_pin_le_two`、`six_5l_tail_pin_exact`、`solveSixFive_iff_of_half`），[SixFiveCandidateExact](TMAM/SixFiveCandidateExact.lean) 证出精确 69,744 归一键，[SixFiveBatchRelease](TMAM/SixFiveBatchRelease.lean) 与 [SixFiveFactorMore](TMAM/SixFiveFactorMore.lean) 在核内抽验覆盖 36,920 键（其余有限表分类由仓库快速求解器核验，不再在 Lean 解释器内展开剩余穷举）。 |
| L3 | 第 III、IV 篇 `6q4l`、`6q5l`。以三列释放、稳定与失稳两类起点及紧确尾针界为接口。 |
| L4（核心纯符号核验完成） | 第 V–VII 篇的任意象限与任意高度核心纯符号定理定向核验：理论 V 定理 1.1 全两条（[GeneralClosure](TMAM/GeneralClosure.lean)、[GeneralFiveCutClose](TMAM/GeneralFiveCutClose.lean)）、命题 1.2 全奇偶宽度任意高无条件版（[GeneralTenSixClose](TMAM/GeneralTenSixClose.lean)，`10 ≤ n, 6 ≤ H`）、定理 3.2 全触地原晶体零尾针化与 $p_{\min}(T)\le H-2$（[GeneralZeroPin](TMAM/GeneralZeroPin.lean)）、定理 4.1 精确上料分解与势函数边界反例（[GeneralFeedDecomp](TMAM/GeneralFeedDecomp.lean)），以及理论 VII 定理 4.3 逐层辅助分量容量与 $4m$ 下界链路（[ForcedWordBounds](TMAM/ForcedWordBounds.lean)）、四象限交替八针上界与 $(PS)^9$ 归约（[FourAlternatingBound](TMAM/FourAlternatingBound.lean)）。 |
