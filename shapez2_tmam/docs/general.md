# 任意象限与共同制造高度

共同高度上限 `H` 约束准备半形、上料与尾部加工。主要构造采用偶数象限及等分半切，奇数象限采用不等分、原位拼接的规则。单次重力与原生切割约定见[理论 I](theory/zh/01-model-and-stability.md)。分层合成与奇数模型见[理论 V](theory/zh/05-general-synthesis.md)。

## 按支撑和半切划定范围

令 $w$ 为**本次半切保留的列数**。偶数的两个出口等宽，奇数按短、长出口分别判断。表中交换失稳和半切失稳都指可制造输入的实际机器输出。

| 范围 | 已证物理性质 | 合成入口 |
|---|---|---|
| 全 $\mathcal K$ 区：$n\le4$ 或 $H\le4$ | 每个可制作状态均稳定，复杂上料可逐层替换。任意宽度四层最多逆推两次尾针，四、六象限收紧至一次 | [四象限任意高度](proofs/02-four-quadrants.md#s02-16)、[六象限四层](6q4l.md)、[四层双排混合条带](proofs/03-general-construction.md#s03-15-strip) |
| 半切稳定、交换可失稳区：$n\ge6$，且 $H=5$ 或 $H\ge6$ 但两侧均 $w\le4$ | 半切输出可原样重切。五层 Pin 恒稳定，偶数象限中恰从十二象限起可以产生无针绕环 | [五层真实半切](proofs/06-forced-words.md#s06-19-h5-all-widths)、[顶针宽度阈值](proofs/03-general-construction.md#s03-17-pin) |
| 四、六象限五层尾针 | 最坏恰需两次。第 4 层没有保留晶体时至多一次 | [两针见证与下界](proofs/07-reductions.md#s07-14-five) |
| 半切可失稳区：$w\ge5$ 且 $H\ge6$ | 半切可留下尚待重结算的真实输出。最小偶数宽度为十，最小奇数宽度为九，九象限只有长侧达到五列 | [半切分界构造](proofs/06-forced-words.md#s06-19-h6)。联合闭包保存切前输入，交换时按原操作结算一次 |

五象限的长半形从五层起可具有无针环，短半形一直在 $\mathcal K$ 中，交换始终稳定。五层五象限的所有可制作状态也稳定，可以按满高列支撑条件压缩堆叠。 [奇数模型](proofs/03-general-construction.md#s03-09)

真实半切可失稳的充要宽高条件为 $H\ge6$ 且 $w\ge5$。联合闭包仍适用于任意宽高，键上界为 $4^{aH}+4^{bH}+3^{nH}$，其中 $a=\lfloor n/2\rfloor$，$b=\lceil n/2\rceil$。 [宽高分界](proofs/06-forced-words.md#s06-19-h6) · [联合闭包](proofs/03-general-construction.md#s03-10)

四层可将[保晶追加与有界顶针逆推](proofs/03-general-construction.md#s03-15-frontier)编成跨列关系。单向脚手架、已知窄片段、双排及断顶条带在稳定切缝下生成[正则的可制半形子语言](proofs/03-general-construction.md#s03-19-language)，整图全域判定仍依赖完整的半形语言。任意偶数宽度的五层合法图形经过[一次纯重结算](proofs/03-general-construction.md#s03-18-settle)即稳定，因此[五层堆叠尾部](proofs/03-general-construction.md#s03-18-tail)只需单层追加、确定的两层上料及纯晶触发。

任意高度固定保留投影的普通格和针时，可按[最终存活晶体](proofs/03-general-construction.md#s03-16-cut)合并切前凭据。[失稳半切族](proofs/03-general-construction.md#s03-17-cut)与[三层互撑族](proofs/03-general-construction.md#s03-18-collars)都能用每缝一列的合法代表。后一族即使仅加左柱已静止，制造时仍必须占右缝邻列。

[含双向支撑条带且双段剥离失败的投影](proofs/03-general-construction.md#s03-19-collars)也可按每缝一列取得全部切割等价类。[同缝选择性删晶族](proofs/03-general-construction.md#s03-20-selective)允许独立命中左缝的两个分量，其带空位的外柱可按[连续柱段的侧向通地条件](proofs/03-general-construction.md#s03-20-intervals)逐段判断。

[跨缝低带的耦合投影](proofs/03-general-construction.md#s03-21-coupled)可把低带并入左半面，拼接后再补普通高梁，得到带针或带空位的单外柱证书。若指定邻列为[断根晶柱](proofs/03-general-construction.md#s03-22-pillar)，六层时制造树恰需同侧两根外列，而相同切割等价类仍有紧实单柱代表。

固定起点的重复结算使用另一种计数。任意正轮数的最小偶数象限数恰为六，六象限构造用 $H=8k$，八象限构造用 $H=6k-1$。 [六象限级联](proofs/05-cascades.md#s05-05) · [八象限级联](proofs/05-cascades.md#s05-04)

## 工序下界：先定来源，再算供料

| 步骤 | 要求 | 入口 |
|---|---|---|
| 排除次数与切向 | 底针反推旧针和地面列；最浅落地记录有紧确 `4m` 宽度界，错层记录用 `n≥3m+e`；逐层独立集、异高割集与单位容量最大流筛选多个必删分量 | [理论 VIII](theory/zh/08-landing-and-capacity-bounds.md)、[底针与错层](proofs/06-forced-words.md#s06-22)、[联合通路筛选](proofs/06-forced-words.md#s06-89) |
| 锁定支撑与释放 | 晶下旧 N 首次下降直达地面；源高度与晶下空间决定由 Pin 顶破还是 Stack 释放。跨半粘连可锁定第一次释放、末轮与切向，记录本身也可能有可预制的替代来源 | [落地条件](proofs/06-forced-words.md#s06-21)、[释放顺序与空间](proofs/06-forced-words.md#s06-33)、[末轮粘连与切向](proofs/06-forced-words.md#s06-49)、[联合顶破谱](proofs/06-forced-words.md#s06-60) |
| 确定最早与最晚供料 | 比较预存容量、低层冻结、屋顶截止及多列合批；要锁定内部窗口，必须同时排除更早预置和更晚补入 | [冻结与截止](proofs/06-forced-words.md#s06-23)、[预存与合批](proofs/06-forced-words.md#s06-27)、[局部屋顶截止](proofs/06-forced-words.md#s06-67)、[高屋顶](proofs/06-forced-words.md#s06-79) |
| 统一排程 | 隔空模块的单间隔、内部区间、释放后缀用同一累计图求最少 Stack、全部最短分配及限额代价；固定交换起点的达到证明单列保存 | [固定起点](proofs/06-forced-words.md#s06-24)、[可变次数窗口谱](proofs/06-forced-words.md#s06-84)、[并行供料及限额](proofs/06-forced-words.md#s06-88) |

### 全来源结论与开放问题

- [理论 VI](theory/zh/06-cascades-and-forced-words.md)保留四象限 `PS^aP`、`PPP` 和一般宽度的末段 `PS^a`。四象限可改写两个内部窗口而至多多用一次 Stack。[理论 VII](theory/zh/07-alternating-reductions.md)另给出以 Pin 开头的完全交替唯一最短词八针上界；这里比较的是最短路线。
- 四象限 `PS^aPP`、`PS^aPS^b` 与六象限 `PS^aP` 的适用高度分别见[卷 06 的三族证明](proofs/06-forced-words.md#s06-15)。[三针](proofs/06-forced-words.md#s06-79)、[四针](proofs/06-forced-words.md#s06-82)、[五针](proofs/06-forced-words.md#s06-83)的宽图构造分别锁定最多两个、三个、四个任意长度的内部窗口，均有可选末尾供料。
- [任意指定交替序列](proofs/06-forced-words.md#s06-01)仍开放。四层已有[左端断顶](proofs/03-general-construction.md#s03-19-broken)、[两端满柱的双高段](proofs/03-general-construction.md#s03-20-roofs)、[内部支点型双高段](proofs/03-general-construction.md#s03-21-support)和[左晶顶任意多高段](proofs/03-general-construction.md#s03-22-language)的充要判据。最后一族可把具有内部支点的整个高段作为一块剥离，再用有限状态识别。
- 分段低带见[单断口判据](proofs/03-general-construction.md#s03-23)与[同一低带的混合来源](proofs/03-general-construction.md#s03-24-origins)。两者可接入四层有界尾部关系，一般端柱、分段低带及完整半形语言仍待刻画。

## 实现与来源

[Python 模型](../synthesis/README.md)提供局部操作和制造证书，[代表配方](../examples/README.md)保留短代码与逐步产物。游戏操作源码入口见[反编译源码导出说明](README.md#更新-shapez-2-反编译源码)，核对版本见[来源指纹](proofs/01-foundations.md#s01-09-h18)。旧专题地址由[来源映射](proofs/sources.json)解析。

[研究总入口](papers/README.md) · [返回总目录](../README.md)
