# 偶数象限与任意高度

模型取偶数象限数 `n` 和共同高度上限 `H`。准备半形、上料与尾部加工共用 `H`；旋转粒度、半切与单次重力顺序见[理论 I](papers/TMAM理论I-模型与不变量.pdf)。下表按问题定位结论和完整证明。

## 物理与可制作性

| 问题 | 已证范围 | 入口 |
|---|---|---|
| 单次重力、列内形状 | 通用 Q/J、晶间隔断、直接下挡、严格减晶及含晶尾部线性界；宽至四列的线形格位一次结算稳定 | [理论 I](papers/TMAM理论I-模型与不变量.pdf)、[模型与不变量](proofs/01-foundations.md) |
| 半切与交换 | 六、八象限的真实半切稳定；六象限五层交换已可失稳；十象限十一层有失稳的真实半切 | [六象限反例](proofs/03-general-construction.md#s03-02)、[四列半切与五列反例](proofs/06-forced-words.md#s06-19) |
| 合成与半形 | 两象限任意高度、偶数象限单层可直接制造；四象限五层有紧凑覆盖，任意高度有两列判据与零尾 Pin 起点闭包；六象限起有带助手列充要判据和多列充分构造 | [两象限与单层](proofs/03-general-construction.md#s03-05)、[4q5l](4q5l.md)、[四象限任意高度](proofs/02-four-quadrants.md#s02-11)、[带助手列](proofs/03-general-construction.md#s03-03)、[逐列脚手架](proofs/03-general-construction.md#s03-04) |
| 一般有限判定与堆叠 | 固定偶数 `n,H` 的真实状态闭包完备；堆叠可分解为一次下料结算与有序上料落点，满足安全条件时才可逐层替换上料 | [理论 I 第 2 节](papers/TMAM理论I-模型与不变量.pdf)、[6q5l](6q5l.md)、[安全追加](proofs/04-stacking.md#s04-02)、[精确输入摘要](proofs/04-stacking.md#s04-06) |
| 固定起点的重复结算 | 八象限可构造恰需任意有限 `k` 轮的起点；最小偶数宽度仍在 6 与 8 之间 | [同列级联](proofs/05-cascades.md#s05-04)、[理论 IV 第 2 节](papers/TMAM理论IV-级联与强制工序.pdf) |

## 工序下界：先定来源，再算供料

| 步骤 | 要求 | 入口 |
|---|---|---|
| 排除次数与切向 | 底针反推旧针和地面列；最浅落地记录有紧确 `4m` 宽度界，错层记录用 `n≥3m+e`；逐层晶体独立集和跨层出口限制必删分量 | [理论 VI](papers/TMAM理论VI-落地记录与空间容量下界.pdf)、[底针与错层](proofs/06-forced-words.md#s06-22)、[跨层通路](proofs/06-forced-words.md#s06-38) |
| 锁定支撑与释放 | 晶下旧 N 首次下降直达地面；源高度与晶下空间决定由 Pin 顶破还是 Stack 释放。跨半粘连可锁定第一次释放、末轮与切向，记录本身也可能有可预制的替代来源 | [落地条件](proofs/06-forced-words.md#s06-21)、[释放顺序与空间](proofs/06-forced-words.md#s06-33)、[末轮粘连与切向](proofs/06-forced-words.md#s06-49)、[联合顶破谱](proofs/06-forced-words.md#s06-60) |
| 确定最早与最晚供料 | 比较预存容量、低层冻结、屋顶截止及多列合批；要锁定内部窗口，必须同时排除更早预置和更晚补入 | [冻结与截止](proofs/06-forced-words.md#s06-23)、[预存与合批](proofs/06-forced-words.md#s06-27)、[局部屋顶截止](proofs/06-forced-words.md#s06-67)、[高屋顶](proofs/06-forced-words.md#s06-79) |
| 统一排程 | 隔空模块的单间隔、内部区间、释放后缀用同一累计图求最少 Stack、全部最短分配及限额代价；固定交换起点的达到证明单列保存 | [固定起点](proofs/06-forced-words.md#s06-24)、[可变次数窗口谱](proofs/06-forced-words.md#s06-84)、[并行供料及限额](proofs/06-forced-words.md#s06-88) |

### 全来源结论与开放问题

- [理论 IV](papers/TMAM理论IV-级联与强制工序.pdf)保留四象限 `PS^aP`、`PPP` 和一般宽度的末段 `PS^a`。四象限可改写两个内部窗口而至多多用一次 Stack。[理论 V](papers/TMAM理论V-交替重排与多窗口参数族.pdf)另给出以 Pin 开头的完全交替唯一最短词八针上界；这里比较的是最短路线。
- 四象限 `PS^aPP`、`PS^aPS^b` 与六象限 `PS^aP` 的适用高度分别见[卷 06 的三族证明](proofs/06-forced-words.md#s06-15)。[三针](proofs/06-forced-words.md#s06-79)、[四针](proofs/06-forced-words.md#s06-82)、[五针](proofs/06-forced-words.md#s06-83)的宽图构造分别锁定最多两个、三个、四个任意长度的内部窗口，均有可选末尾供料。
- [任意指定交替序列](proofs/06-forced-words.md#s06-01)仍未证明或证伪。独立预制的屋顶能设定给定 Pin 次数下的窗口，不能排除较少 Pin 的替代来源；五个内部窗口首先需要能全局排除五针并达到六针的成品。
- 往一般合成推进时，优先补四象限全高度的目标逆推与三列真实切后半形判据，再处理宽半形不稳定所需的来源凭据。奇数象限须先明确不等宽出口的对齐与拼接规则，再讨论覆盖。

## 实现与来源

[Python 模型](../synthesis/README.md)提供局部操作和制造证书，[代表配方](../examples/README.md)保留短代码与逐步产物。游戏操作源码入口见[反编译源码导出说明](README.md#更新-shapez-2-反编译源码)，核对版本见[来源指纹](proofs/01-foundations.md#s01-09-h18)。旧专题地址由[来源映射](proofs/sources.json)解析。

[研究总入口](papers/README.md) · [返回总目录](../README.md)
