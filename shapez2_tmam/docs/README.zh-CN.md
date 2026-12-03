[English](README.md) | 简体中文

# 二代 TMAM 理论与证明文档库

本目录对应二代 TMAM 主链路的第 1 层（**理论核心**），收录七篇中英双语理论论文、范围导览与九卷完整参考证明。

## 按范围阅读

| 范围 | 判定与实现 |
|---|---|
| [4 象限 4 层](4q4l.md) | 无目录逆推，Python 完整模式 |
| [4 象限 5 层](4q5l.md) | 完整合成、Mari 对照和原生四帧电路 |
| [6 象限 4 层](6q4l.md) | 三列半形充要判据，Python 完整模式 |
| [6 象限 5 层](6q5l.md) | 归一半形全部判定、堆叠约化和两次尾针紧确界 |
| [任意象限与共同制造高度](general.md) | 支撑与半切分界、奇偶联合闭包、级联及工序下界 |

## 子目录分工

| 子目录 | 内容 |
|---|---|
| [papers/](papers/README.md) | 中英对齐的七篇理论论文、A4 PDF 与编译器 |
| [theory/](theory/README.md) | 中英文 Markdown 源码、篇章索引与排版规范 |
| [proofs/](proofs/README.md) | 按主题收拢的九卷完整参考证明（含电路与外部资料卷）及 134 篇原专题映射 [sources.json](proofs/sources.json) |
| `assets/` | 证明与示例引用的示意图（SVG / PNG）及长短代码文本 |

主线阅读建议从 [研究汇编与结论导航](papers/README.md) 开始；工程实现与蓝图资料返回 [二代 TMAM 总目录](../README.zh-CN.md)。

## 更新 Shapez 2 反编译源码

本机反编译源码位于 `D:\project\shapez\DecompiledSource`，与 `ShapezToolkit` 同级。Steam 更新游戏后可用 `ilspycmd`（已验证版本 `9.1.0.7988`）重新导出，查阅新版本游戏逻辑时按需在[卷 01 来源记录](proofs/01-foundations.md#s01-09-h18)中登记 `version`、`buildid` 与 DLL SHA-256。
