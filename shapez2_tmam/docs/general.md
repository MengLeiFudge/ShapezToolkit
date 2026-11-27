# 任意象限与共同制造高度

共同高度上限 `H` 约束准备半形、上料与尾部加工。主要构造采用偶数象限及等分半切，奇数象限采用不等分、原位拼接的规则。单次重力与原生切割约定见[理论 I](papers/TMAM理论I-模型与不变量.pdf)、[奇数模型](proofs/03-general-construction.md#s03-09)。

## 物理与可制作性

| 问题 | 已证范围 | 入口 |
|---|---|---|
| 单次重力、列内形状 | 通用 Q/J、晶间隔断、直接下挡、严格减晶及含晶尾部线性界；宽至四列的线形格位一次结算稳定 | [理论 I](papers/TMAM理论I-模型与不变量.pdf)、[模型与不变量](proofs/01-foundations.md) |
| 半切与交换 | 任意宽度四层以内可制作状态均稳定。两侧至少三列时，五层交换已可失稳。真实半切须至少保留五列才可能失稳，十象限和九象限长半面均以六层为界 | [整图稳定与半切的宽高分界](proofs/06-forced-words.md#s06-19-h6)、[奇数模型](proofs/03-general-construction.md#s03-09) |
| 小宽度合成 | 一、两象限任意高度和任意宽度单层可直接制造。四象限任意高度可从目标逆推到真实两列半形 | [单象限](proofs/03-general-construction.md#s03-09)、[两象限](proofs/03-general-construction.md#s03-05)、[四象限整图逆推](proofs/02-four-quadrants.md#s02-16) |
| 一般有限判定 | 真实半形和精确上料摘要可联合闭包。六象限三列可进一步静态筛选剥离方向；两方向均失败时仍可能用堆叠构造 | [两种目录](proofs/03-general-construction.md#s03-10)、[六象限三列](proofs/03-general-construction.md#s03-11)、[上料摘要](proofs/04-stacking.md#s04-06) |
| 固定起点的重复结算 | 任意正轮数的最小偶数象限数恰为六。六象限构造用 `H=8k`，八象限构造用 `H=6k−1` | [六象限宽度下界](proofs/05-cascades.md#s05-05)、[八象限低高度构造](proofs/05-cascades.md#s05-04) |

## 工序下界：先定来源，再算供料

| 步骤 | 要求 | 入口 |
|---|---|---|
| 排除次数与切向 | 底针反推旧针和地面列；最浅落地记录有紧确 `4m` 宽度界，错层记录用 `n≥3m+e`；逐层独立集、异高割集与单位容量最大流筛选多个必删分量 | [理论 VI](papers/TMAM理论VI-落地记录与空间容量下界.pdf)、[底针与错层](proofs/06-forced-words.md#s06-22)、[联合通路筛选](proofs/06-forced-words.md#s06-89) |
| 锁定支撑与释放 | 晶下旧 N 首次下降直达地面；源高度与晶下空间决定由 Pin 顶破还是 Stack 释放。跨半粘连可锁定第一次释放、末轮与切向，记录本身也可能有可预制的替代来源 | [落地条件](proofs/06-forced-words.md#s06-21)、[释放顺序与空间](proofs/06-forced-words.md#s06-33)、[末轮粘连与切向](proofs/06-forced-words.md#s06-49)、[联合顶破谱](proofs/06-forced-words.md#s06-60) |
| 确定最早与最晚供料 | 比较预存容量、低层冻结、屋顶截止及多列合批；要锁定内部窗口，必须同时排除更早预置和更晚补入 | [冻结与截止](proofs/06-forced-words.md#s06-23)、[预存与合批](proofs/06-forced-words.md#s06-27)、[局部屋顶截止](proofs/06-forced-words.md#s06-67)、[高屋顶](proofs/06-forced-words.md#s06-79) |
| 统一排程 | 隔空模块的单间隔、内部区间、释放后缀用同一累计图求最少 Stack、全部最短分配及限额代价；固定交换起点的达到证明单列保存 | [固定起点](proofs/06-forced-words.md#s06-24)、[可变次数窗口谱](proofs/06-forced-words.md#s06-84)、[并行供料及限额](proofs/06-forced-words.md#s06-88) |

### 全来源结论与开放问题

- [理论 IV](papers/TMAM理论IV-级联与强制工序.pdf)保留四象限 `PS^aP`、`PPP` 和一般宽度的末段 `PS^a`。四象限可改写两个内部窗口而至多多用一次 Stack。[理论 V](papers/TMAM理论V-交替重排与多窗口参数族.pdf)另给出以 Pin 开头的完全交替唯一最短词八针上界；这里比较的是最短路线。
- 四象限 `PS^aPP`、`PS^aPS^b` 与六象限 `PS^aP` 的适用高度分别见[卷 06 的三族证明](proofs/06-forced-words.md#s06-15)。[三针](proofs/06-forced-words.md#s06-79)、[四针](proofs/06-forced-words.md#s06-82)、[五针](proofs/06-forced-words.md#s06-83)的宽图构造分别锁定最多两个、三个、四个任意长度的内部窗口，均有可选末尾供料。
- [任意指定交替序列](proofs/06-forced-words.md#s06-01)仍未证明或证伪。五个全局内部窗口的下一步是从成品排除五针来源，并给出与五个供料窗口兼容的六针制造树。
- 联合闭包已给出三列及宽半形的有限充要判定。后续合成研究可把三列的支撑转交压缩为局部充要条件，并缩小宽半形的切前输入候选。

## 实现与来源

[Python 模型](../synthesis/README.md)提供局部操作和制造证书，[代表配方](../examples/README.md)保留短代码与逐步产物。游戏操作源码入口见[反编译源码导出说明](README.md#更新-shapez-2-反编译源码)，核对版本见[来源指纹](proofs/01-foundations.md#s01-09-h18)。旧专题地址由[来源映射](proofs/sources.json)解析。

[研究总入口](papers/README.md) · [返回总目录](../README.md)
