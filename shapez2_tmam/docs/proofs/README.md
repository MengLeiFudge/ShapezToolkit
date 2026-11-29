# TMAM 完整证明卷

本目录保存按主题合并的九卷完整证明。主线阅读从 [`../papers/README.md`](../papers/README.md) 开始；这里用于查阅定理全文、原专题路径和证明锚点。

## 九卷

1. [模型、不变量与物理闭包](01-foundations.md)
2. [四象限的完整合成与来源判定](02-four-quadrants.md)
3. [六象限与一般偶数象限构造](03-general-construction.md)
4. [堆叠约化与上料构造](04-stacking.md)
5. [重复下落与空间构造](05-cascades.md)
6. [全局强制工序与精确下界](06-forced-words.md)
7. [顶破约化与候选排除](07-reductions.md)
8. [时序电路、程序与实现记录](08-circuits.md)
9. [Mari 与外部研究记录](09-sources.md)

`sources.json` 的 `sources` 保存 134 个原专题的路径、SHA-256 和迁移锚点。`addenda` 登记合卷后新增证明的卷号与锚点。

## 常查证明

| 主题 | 入口 |
|---|---|
| 物理与不变量 | [通用低部前缀和高次数尾针消去](01-foundations.md#s01-08)、[无环稳定化](01-foundations.md#s01-20)、[理论 I 的晶间隔断和四列线段证明](../theory/zh/01-model-and-stability.md) |
| 目标逆推与真实半形 | [四象限任意高度](02-four-quadrants.md#s02-16)、[六象限四层](03-general-construction.md#s03-12)、[奇数模型](03-general-construction.md#s03-09)、[联合闭包](03-general-construction.md#s03-10) |
| 任意宽度四层 | [双排混合条带](03-general-construction.md#s03-15-strip)、[四列稳定切缝](03-general-construction.md#s03-15-seams)、[左端断顶条带](03-general-construction.md#s03-19-broken)、[共用低带的双高段](03-general-construction.md#s03-20-roofs)、[内部支点](03-general-construction.md#s03-21-support)、[多高段整段剥离](03-general-construction.md#s03-22-blocks)、[有界尾部逆推](03-general-construction.md#s03-15-frontier) |
| 四层分段低带 | [单断口判据与双降配方](03-general-construction.md#s03-23)、[独立锚点匹配](03-general-construction.md#s03-24-matching)、[右满柱族混合来源](03-general-construction.md#s03-24-origins)、[双锚点禁形](03-general-construction.md#s03-24-rigid) |
| 六象限五层 | [无针环半形](03-general-construction.md#s03-13)、[三列半形与整图逆推](03-general-construction.md#s03-14)、[堆叠约化](04-stacking.md#s04-21)、[两次尾针紧确界](07-reductions.md#s07-14-five) |
| 任意宽度五层 | [顶针稳定性](03-general-construction.md#s03-16-pin)、[十二象限精确阈值](03-general-construction.md#s03-17-pin)、[一次重结算](03-general-construction.md#s03-18-settle)、[堆叠尾部算子](03-general-construction.md#s03-18-tail) |
| 真实半切等价 | [保留晶体的精确等价类](03-general-construction.md#s03-16-cut)、[依赖弃侧的失稳半切](03-general-construction.md#s03-17-cut)、[满高外柱证书与两缝下界](03-general-construction.md#s03-18-collars)、[双段剥离失败时的单外柱分类](03-general-construction.md#s03-19-collars)、[同缝选择性删晶](03-general-construction.md#s03-20-selective)、[非可分离边列的外柱证书](03-general-construction.md#s03-21-coupled)、[固定外邻列的制造下界](03-general-construction.md#s03-22-pillar) |
| 整图、半切与首针 | [六象限首针的跨半条件](06-forced-words.md#s06-13)、[四层整图稳定与半切的宽高分界](06-forced-words.md#s06-19-h6) |
| 落地和空间 | [最浅 $4m$ 界](06-forced-words.md#s06-18)、[逐层容量](06-forced-words.md#s06-20)、[无中停落地](06-forced-words.md#s06-21)、[底针、错层与预存](06-forced-words.md#s06-22)、[联合通路筛选](06-forced-words.md#s06-89) |
| 强制次数与供料 | [全局窗口判据](06-forced-words.md#s06-14)、[四记录与四个内部窗口](06-forced-words.md#s06-83)、[随实际次数变化的窗口谱](06-forced-words.md#s06-84)、[统一累计图与限额](06-forced-words.md#s06-88) |

更多主题见[任意高度研究导览](../general.md)。
