# 原生蓝图编译器后端

`compile_program(program, channel_base)` 接收共享 [`Program`](../compiler_contract.py)，返回原生岛蓝图数据和接口表。`export_program(program, channel_base, output)` 写出 `.spz2bp` 和同名 `.json`。公开频道按参数声明顺序连续分配，最后一个频道发布返回值。调用方独占这些频道，并按接口表的 `settling.hold_signal_ticks` 保持整组有效输入后采样。布尔值用原生整数 0 和 1，图形和颜色允许空信号。输入类型、局部变量赋值和循环上界服从共享格式的约定。

在仓库根目录可以单独导出手写的补料方法。`append_five` 的输入依次是初始下料和五份从低到高排列的上料。

```bash
python -m shapez2_tmam.circuits.compiler_backend append_five --channel-base 1700010 --output append_five.spz2bp
```

后端先合并到达同一无环块的路径，按访问上界展开循环，并将非递归调用就地编译。相同谓词共用门，能够由布尔真值等价关系合并的路径共用信号。布尔、比较和虚拟加工使用原生门。`add` 支持编译时常量，也能为分支产生的有限整数取值生成选择电路。后端最多枚举 256 组操作数，用分支条件排除不可达组合，并检查有符号 32 位结果。任意取值的运行时整数只支持与恒零相加。图形操作采用四象限五层规则。

组合网表优先在一块 3×3 平台的三个建筑层上布置。布线前合并等价门和整组等价的选择总线。连续四次同向四分之一圈旋转等于原输入，同一输入转到同一方向也只生成一条路径。接口表的 `logic_gates_before_reuse` 是合并前的门数，`logic_gates` 是实际布置的门数。若合并后布线失败，后端尝试原门网。

单整数输入、整数返回的方法在常规布线失败时可尝试区间译码。后端只重建由输入与整数字面量比较、布尔组合和互斥常量选择构成的门网。比较端点将有符号 32 位输入划分为最多 128 个区间。相邻区间返回相同值时合并，较大的选择表分组接入索引和结果线，减小单根线的扇出和合流。越界路径沿用原方法的返回值。

常规摆法和适用的区间译码都未布通时，组合编译会沿依赖深度从输入侧到输出侧分列。同一列按上游门所在的行排列，再把门分散到三个建筑层。它使用相同的端口、布线和核对规则。

导出前按实际建筑端口逐一核对来源。采样保持期按最终接线的依赖深度保守计算，适用条件遵循[信号传播说明](../../docs/proofs/08-circuits.md#s08-34)。接口表也列出公开频道、建筑层用量和全局收发器数量。

## 相邻平台的原生飞线

单方法和多字段组合编译在单板摆放失败时会尝试两个横向相邻的 3×3 平台。切分时同一选择总线的全部驱动留在同一块板上，每张跨板信号网只占一对短距口。布局器逐一核对飞线配对和实际输入来源，并将飞线计入最长依赖路径。调用方按接口表的 `settling.hold_signal_ticks` 等待再采样。双板接口表的 `short_range_links` 记载短距口对数，`island_footprint_chunks` 为 `[6, 3]`。找不到可走线的切口时，编译会报告失败。

同一模块拆到多个平台时，可把有数据依赖的 3×3 平台放在同一岛层，让相对的缺口对齐，再用 `WireTransmitterSenderInternalVariant` 和 `WireTransmitterReceiverInternalVariant` 跨缝。端口各占一格，发送器从背面接线，接收器从正面出线。以朝东、相距三个区块的两个未旋转平台为例，发送器放在岛内 `(37, -10, L)`，接收器放在 `(-18, -10, L)`，两者 `R=0` 且使用同一个建筑层 `L`。全局间距是 `60 - 18 - 37 = 5` 格，达到游戏 `PortSystem` 允许的上限。普通边缘的可建格间距为 7 格，连续导线无法跨缝。Mari 的 `TMAM Brain Exo` 原生蓝图中有 128 对跨 3×3 平台的同层短距口，覆盖建筑层 0、1、2。

短距口沿水平方向查找同高、同朝向的另一端，允许间距为 2～5 格。岛层相差一层时，全局高度相差 `20 + L₂ - L₁`，最小为 18 格。跨岛层的计算需要改为同岛层摆放，或经过有公开参数与返回值的模块接口。导出时应以最终平台坐标检查缺口占地、验证发送器与接收器唯一配对，并逐输入核对穿过飞线后的实际驱动来源。[短距端口配对](../../mari/blueprint.py)

飞线把两端纳入本地信号图。用飞线替换前馈中转时须按最终接线重算保持期。固定折叠的状态和计算模块依赖各方向 12 个信号刻的无线延迟，替换它们的往返链路需要重新设计状态推进与采样时序。[本地更新顺序与无线延迟](../../docs/proofs/08-circuits.md#s08-05)

## Rust 布线与回放

在仓库根目录编译一次即可启用。`rustc` 须支持 Rust 2024，库只依赖 Rust 标准库。Windows PowerShell 命令如下。

```powershell
New-Item -ItemType Directory -Force .codex/tmp | Out-Null
rustc --edition=2024 --crate-type cdylib -C opt-level=3 -C codegen-units=1 -C panic=abort shapez2_tmam/circuits/compiler_backend/_native.rs -o .codex/tmp/shapez_native.dll
```

新进程依次查看 `SHAPEZ_NATIVE_LIBRARY`、旧 `SHAPEZ_ROUTER_LIBRARY` 和 `.codex/tmp/shapez_native.dll`。Linux 和 macOS 的默认文件名分别是 `libshapez_native.so` 和 `libshapez_native.dylib`。缺少可加载库时使用 Python。旧寻路库仍可用于寻路。设 `SHAPEZ_PURE_PYTHON=1` 可强制用 Python 对照。

Rust 批量评分候选器件位置、复用板面与寻路工作区、连接原生端口，并逐批更新信号。Python 提交器件和路径，复核飞线配对、整条路径的占格与最终接线。重导沿用同一候选排序和原生格式。

### Windows P 核并行

`ported_leaf_recipe` 的独立子板和六个宏块各用一轮 `spawn` 进程池布线，按输入顺序合装。每个子进程独立处理自己的候选，池退出后才进入下一轮。较大的 Rust 候选评分按原点分块，评分汇总后沿用原排序键。进程池内的 Rust 评分走串行，避免叠加两个 worker 预算。

默认 `SHAPEZ_WORKERS=auto`。Windows 按当前处理器组和进程允许掩码识别可用的最高效率类核心，至少留一颗 P 核，全部 E 核留给系统。指定正整数可降低上限。`SHAPEZ_WORKERS=1` 在同一 Windows 亲和度预算内走串行。叶端导出总控和工作进程使用 Below Normal。非 Windows 使用串行路径。

`ported_replay.BatchReplay.batch(width, values)` 按游戏批宽返回 1～4 刻的全部公开和观察信号。长信号窗可用 `advance(ticks, values, pattern=(4, 1, 4, 1))` 一次推进。默认返回末刻，`trace=True` 返回逐刻采样，`trace='changes'` 返回首刻及每次变化的 `(刻偏移, 采样)`，可用 `outputs` 指定观察口。每次调用从给定批长序列的首项开始，末批按剩余刻数截短。有线图在缓冲稳定且无无线活动时可跳过完整批长循环。

回放保持 12 刻无线延迟与同刻多驱动合并。`quadrants`、`max_layers` 默认为 4 和 5，也可用 `quadrants=6, max_layers=4` 核对六象限四层网表。批处理、寻路和端口连接均在调用线程执行。重导和对抗回放按仓库约定逐项串行运行。

## 共享输入的多字段组合导出

`fields.compile_fields(programs, input_channels=..., output_channels=...)` 将多个方法布置到共用输入的组合电路。`programs` 的键是输出字段，值是返回该字段的 `Program`。各方法的输入顺序、名称和类型须一致，生成的电路共用这些接收器。两张频道表须覆盖全部输入和输出，频道由调用方独占且互不重复。`fields.export_fields` 可写出原生 `.spz2bp` 和同名接口表。

`compile_fields` 和 `export_fields` 都接受可选的 `publish_when`。它的键是需要控制发布的输出字段，值是接收同一组参数且返回 `BOOL` 的 `Program`。条件为假时，字段发空信号。条件为真时，字段发方法返回的原值，包括整数槽号 `0`。接口表的 `publish_when` 列出配置的条件方法。读端按 `settling.hold_signal_ticks` 等待输入和条件稳定后采样。

例如，`synthesis/direct_recipe.py` 中的工序、下料槽、上料槽和目标槽方法都接收 `address`、`length`，可按 `opcode`、`a`、`b`、`destination` 组合导出。`address` 和四个输出用 `stage_memory.WRITE_BUS` 的频道，`length` 用 `stream_controller.PROGRAM_LENGTH`。接口表的 `reserved_channels` 列出实际占用的每个频道，按 `settling.hold_signal_ticks` 保持整组输入后采样。

## 有线定步状态更新

`ported_state_steps.compile_state_steps(programs, steps, initial=..., clock_channel=...)` 接受一组同签名 `Program`。入口同时读取整组旧状态，每个方法返回同名字段的下一值。字段可以混用形状、布尔和有符号整数。`initial` 指定固化的字段初值，其余从 `initial_<字段>` 进线。所有结果随 `done` 发布，可在保持期内重复读取。

传 `--clock` 导出带六频道共享时钟的蓝图，调用方独占这六个频道。省略该选项时，接入共享的 `p0`、`p1`、`p2`、`armed` 四条有线相位。内置时钟用 `enable=0` 至少保持 96 刻复位，外接时钟以 `armed=0` 复位。准备初值后启动，等 `done=1` 再取结果。每相 48 刻，每轮 384 刻。控制器以形状逐层递减计数，五轮以上每转一周再拆一层。编译核对四相窗口有至少 32 刻余量，反馈分量中板内飞线为零。

```bash
out=.codex/tmp/deliverables/wired-factory
python -m shapez2_tmam.circuits.compiler_backend.ported_state_steps \
  shapez2_tmam/synthesis/direct_stack.py --steps 5 --clock \
  --field remaining=direct_scan_remaining --field valid=direct_scan_valid \
  --field replay=direct_scan_replay --output "$out/direct-scan-wired.spz2bp"
python -m shapez2_tmam.circuits.compiler_backend.ported_direct_scan_audit \
  "$out/direct-scan-wired.spz2bp" --output "$out/direct-scan-wired.ticks.json"
```

`ported_direct_root` 默认接收 `target`，返回五轮后的 `remaining`、`valid`、`replay` 以及 `accepted`、`length`。`--initial` 可另外传入 `valid` 和 `replay` 作为初值。`--production` 在入口核对稳定性，从 `target` 和 `address` 生成就绪位、订单头和基础料。订单不接受时，`length`、`replay`、`base` 发空信号。

```bash
python -m shapez2_tmam.circuits.compiler_backend.ported_direct_root \
  --production --output "$out/direct-production.spz2bp"
python -m shapez2_tmam.circuits.compiler_backend.ported_tail_node \
  --output "$out/tail-node-wired.spz2bp"
```

`ported_tail_node` 按旧整厂的 `tail-node-inputs` 两板边界接收 S 候选五行、四列上界、列 A 汇总和原图晶体信息，发布 q3 材料字与顶针总许可。同名 JSON 的 `legacy_ports` 对照旧频道和新有线端口名称。

`ported_half` 从五层原色行逐列推进列 A 状态，按标准半形的原生半切、两列判据及晶色范围判定。公开 `target`、`enable` 和七个判定字段，逐格信号在部件内部使用。

```bash
python -m shapez2_tmam.circuits.compiler_backend.ported_half \
  --output "$out/half-4q5l-wired.spz2bp"
```

## 固定次数的时序复用

`timed.compile_fold(program, steps, channel_base)` 编译一个 `(累积值, 本轮输入) → 累积值` 方法。从 `initial` 开始依次折叠 `item0` 至 `item{steps-1}`，支持 1～8 轮。状态模块占一块平台，四条频道在状态与计算模块之间传递当前索引、当前累计值、下一索引和下一累计值。

```bash
python -m shapez2_tmam.circuits.compiler_backend append_five_timed --channel-base 1700020 --output append_five_timed.spz2bp
```

在 `run=0` 时给出整组 `initial` 和 `item` 并按接口表等待复位，再一次置 `run=1`。保持整组输入，达到采样时间且 `done=1` 后读取 `result`。空图形也是有效结果。

状态和计算模块的本地门网均无环。记 `S(t)` 为状态模块发布的索引和累计值，`F` 为按索引运行一步的计算。复位时 `S(t)=(0, initial)`，一个往返后状态模块持续收到 `F(0, initial)`。启动后 `S(t)=F(S(t−24))`，第一轮在 `run` 抵达状态模块时已经可读。其余每轮相隔 24 tick，末轮索引和结果在后续往返中保持。运行前提见[固定频道边](../../docs/proofs/08-circuits.md#s08-05)。

采样时间包含启动和结果的各一次 12 tick 频道传播、后续各轮的 24 tick 往返及余量。生产编译核对常量、端口和收发频道。游戏内导入和时序观察单独验收。

### 同步更新多个状态字段

`timed.compile_state_fold(programs, steps, channel_base)` 按 `programs` 的映射顺序定义状态字段。映射的每个值是一个 `Program`，其入口按该顺序接收所有旧字段，再接收本轮 `item`。传入 `round_values` 时，各入口多接一个 `int` 参数，时序电路把相应轮的值传给它。它返回映射键所指字段的下一值。各入口的参数类型须一致，每个字段的初值、旧值、下一值和结果使用同一类型。

同一轮的各个入口共用同一份旧状态和当前 `item`。所有下一值都有相同的 12 tick 回程延迟，由状态平台同时发布到下一轮。复位、每轮 24 tick 的往返和 `done` 采样协议与单字段一致。向 `initial_<字段>` 提供初值，完成后从 `result_<字段>` 读取结果。频道表的 `module_links` 按两个方向列出索引以及各字段的类型和频道。

状态平台每侧占用 `2N+2` 个无线口，`N` 为字段数。计算平台最多接收 `N+1+steps` 个频道。逐轮输入模式按每侧最多 10 个无线口分配频道，最多支持四个字段，四字段最多折叠五轮。单板容量或走线不足时，后端按输出依赖分组，优先把共享计算较多的输出留在同一计算模块。每个模块只接收其输出依赖的输入。

每组最多三个输出可共用一对同岛层的相邻板。多输出分板优先均衡门数，布线失败时再拆小组。飞线端口共享一个 `SignalPortTransferSimulation`，按同一信号 tick 读取并写出。整件批量导入或完整重载后，这段前馈路径与两侧的本地导线属于同一无环更新图。状态与计算之间仍按每向 12 tick 传输，往返为 24 tick。

`worker_logic_gates_before_reuse` 和 `worker_logic_gates_after_reuse` 统计拆板前的计算门网。`worker_logic_gates` 是实际布置的计算门数总和。`worker_partitions` 和 `worker_ports` 分别列出各计算模块的输出分组及实际收发频道，`worker_layout_failures` 记录导致拆板或退回原门网的走线问题。使用飞线时，`worker_platforms` 给出每个计算模块的平台数，`short_range_links` 给出飞线端口对数。

```bash
python -m shapez2_tmam.circuits.compiler_backend scalar_ring_timed --channel-base 1700060 --output scalar_ring_timed.spz2bp
```

这个例子有两个整数状态 `a`、`b` 和三个布尔 `item`。每轮输入为 1 时，两字段各取对方的旧值。给定初值 `a=3`、`b=7`，依次输入 `1, 0, 0`，预期结果是 `a=7`、`b=3`。

堆叠前缀用 `synthesis/row_support.py` 的 `stack_scan_q0` 至 `stack_scan_q3` 作为四个更新入口，并传入 `round_values=(5, 4, 3, 2, 1)`。`initial_q0` 至 `initial_q3` 接四列初值，`item0` 至 `item4` 接从顶到底排列的单层支撑代码，`synthesis/prefix_closure.py` 的 `stack_scan_rows` 可生成这五份输入。若更新入口需要零起算的轮序号，传入 `round_values=tuple(range(steps))`。轮值列表必须与轮数相等。

### 固定轮数、常驻输入与轮值

`timed.compile_state_steps(programs, steps, channel_base)` 执行 1～32 轮，支持 1～4 个状态字段。各入口按映射顺序接收全部旧字段，下一轮同时使用各入口的返回值。公开频道为 `run`、各字段的初值、`done` 和各字段的结果。

用 `held_inputs=("material", "direction")` 增加具名公开输入。各入口在旧字段后按该顺序声明同名、同类型的参数。常驻输入频道排在原有保留范围之后，由需要它们的计算板直接接收。调用方从复位开始保持同一组常驻输入，直到采样结束。

用 `round_values=(5, 4, 3, 2, 1)` 为五轮提供整数轮值。各入口追加一个 `int` 参数，当前轮值由计算板从内部索引生成。

四状态的状态板每侧用满 10 个无线口。当一块计算板需要四个旧值和索引时，可再接 5 个常驻输入。输出拆到多块计算板时，每块只接所需的输入，容量按每块实际接收端口计算。

把 `synthesis/direct_stack.py` 的 `direct_scan_remaining`、`direct_scan_valid`、`direct_scan_replay` 按 `remaining`、`valid`、`replay` 的顺序编译并传入，设置 `steps=5`。`initial_remaining` 接原图，`initial_valid` 接稳定性判定，`initial_replay` 留空。按接口表复位和启动，待 `done=1` 后读取材料检查和回放。

## 连续调用定步模块

`module_caller` 从定步模块的 JSON 接口表读取参数和结果频道、复位等待和采样等待。每次调用在复位阶段先发布全部参数，再等被调用板的 `done` 清零和复位时间到期后启动。达到采样时间并读到新的 `done=1` 时，调用器锁存本次结果，再推进到下一次调用。批次 `done=1` 时，各次结果可从各自的频道读取，包括空图形和整数 `0`。

调用清单包含 1～4 组参数。每组按接口表给全除 `run` 之外的输入，每个参数使用 `{"literal": 值}` 或 `{"channel": 频道}`。频道参数须从复位前保持到批次完成。按生成接口表把 `enable` 保持为 `0` 到复位时间，再置为 `1`。需要重跑时先完整复位。

超过三次无线传递的等待用一套计数器。切换阶段时重新计数，复位和采样达到各自等待时间后发布对应阶段号，调用器仍检查阶段号和被调用板的 `done`。结果频道沿用原等待链的分配。

四列样件的复位和采样分别等 264、168 信号 tick，等待硬件从 22 块减到 2 块，合装后共 16 块平台、13,882 个建筑。

前缀列读取样件使用同一个定步模块，先读第一列全高，再读第二列的两层前缀。下面的命令在仓库根目录执行，`--callee` 将被调用的原生蓝图一起布置。

```bash
python -m shapez2_tmam.circuits.compiler_backend.module_caller \
  shapez2_tmam/blueprints/验收/电路/双半形/read-prefix-column.json \
  shapez2_tmam/circuits/compiler_backend/column-caller-calls.json \
  --channel-base 1700900 \
  --callee shapez2_tmam/blueprints/验收/电路/双半形/read-prefix-column.spz2bp \
  --output column-caller.spz2bp
```

用 `--result 字段名` 只锁存指定的结果，可重复添加该选项。省略该选项时锁存全部结果。四列调用从 `1700898`～`1700901` 分别读取四份已转到 q0 的图形，只锁存四份 `result_word`。

```bash
python -m shapez2_tmam.circuits.compiler_backend.module_caller \
  shapez2_tmam/blueprints/验收/电路/双半形/read-prefix-column.json \
  shapez2_tmam/blueprints/验收/电路/双半形/read-four-columns-calls.json \
  --channel-base 1700930 --result result_word \
  --callee shapez2_tmam/blueprints/验收/电路/双半形/read-prefix-column.spz2bp \
  --output read-four-columns.spz2bp
```

### 接续上一级调用

用 `--enable-channel` 接上一级的 `done`。上一级保持 `done=1` 时，下一级继续调用并保留各次结果。换单时，按下一级接口表将 `enable` 保持为 `0` 至少一整个复位期。

用 `--parameter-hold-signal-ticks` 为首轮增加参数稳定时间。调用器从首轮复位阶段起等满稳定时间与定步板复位时间之和，并等定步板的 `done=0` 才启动。后续各轮只等定步板复位时间及 `done=0`。两个等待值分别向上取整到 12 信号 tick。

含晶双半形样件与 `read-four-columns.spz2bp`、`seed-pair-0.spz2bp`、`seed-pair-1.spz2bp` 合用。四列的 `done` 频道为 `1700932`，两块参数板提供 `1701040`～`1701049` 的输入组。下一级首轮等待 `1920 + 264 = 2184` tick，第二轮等待 264 tick。下一级的 `done` 为 `1701062`，两个 `result_required` 分别为 `1701089` 和 `1701090`。

```bash
python -m shapez2_tmam.circuits.compiler_backend.module_caller \
  shapez2_tmam/blueprints/验收/电路/双半形/seed-crystal-half.json \
  shapez2_tmam/circuits/compiler_backend/seed-half-calls.json \
  --channel-base 1701060 --enable-channel 1700932 \
  --parameter-hold-signal-ticks 1920 --result result_required \
  --callee shapez2_tmam/blueprints/验收/电路/双半形/seed-crystal-half.spz2bp \
  --output seed-half-caller.spz2bp
```

### 连续调用组合模块

组合接口支持 1～5 组调用。每组按接口表提供全部输入，参数可来自字面量或频道。调用器从 `settling.hold_signal_ticks` 读取稳定时间，再为参数选通预留一次无线传递。组合模块本身没有 `run` 或 `done`，调用器等每组参数满时后锁存结果。批次 `done=1` 时读取各次结果。

`pack-prefix-row` 的稳定时间是 1984 信号 tick，每组从选通阶段起等待 2004 tick。五组样件共用同一对计算平台，计算平台之间沿用原生短距接线。按从高到低的顺序，结果在 `1701133`～`1701137`，批次 `done` 在 `1701122`。

```bash
python -m shapez2_tmam.circuits.compiler_backend.module_caller \
  shapez2_tmam/blueprints/验收/电路/双半形/pack-prefix-row.json \
  shapez2_tmam/circuits/compiler_backend/pack-prefix-row-calls.json \
  --channel-base 1701120 \
  --callee shapez2_tmam/blueprints/验收/电路/双半形/pack-prefix-row.spz2bp \
  --output pack-prefix-row-caller.spz2bp
```

### 五层行编码接入双半形闭包

`prefix_scan_wiring` 与验收册的切向转换、四列读取、两块 `seed-pair`、`seed-two-halves`、两块 `restore-seed` 和 `paired-prefix-scan` 合用。导入件已经包含原层读取和行编码。批次开关沿用四列的 `1700930`。从该开关复位开始保持目标与切向不变，直到闭包结果读完。

并行读取板从底到顶将原色单层发布到 `1701200`～`1701204`。行编码使用本层与紧邻下层，只有第 1 层的 `ground=1`，其下层为空。空顶层保留为空信号，第 5 至第 1 层依次进入 `1700770`～`1700774`。

批次开关拉高后，首组相位等待 4380 信号 tick，包含切向转换的 448 tick、原层读取的 1920 tick、行编码和参数选通时间。其余四组各等 2004 tick。原层读取持续发布，换单复位清空已锁存的行编码和闭包启动信号。

行编码 `1701252` 和两半预处理 `1701072` 均为 `1` 后，启动电路再等待 708 信号 tick，覆盖恢复列序和闭包复位，然后置 `1700760=1`。保持开关为 `1`，按闭包接口表等满采样时间并读到 `1700765=1` 后取四列高度。换单时将批次开关置 `0` 至少 384 tick，下一轮重读五层。

```bash
python -m shapez2_tmam.circuits.compiler_backend.prefix_scan_wiring \
  --circuits shapez2_tmam/blueprints/验收/电路 \
  --rows shapez2_tmam/blueprints/验收/电路/原层读取/read-five-rows.spz2bp \
  --output prefix-scan-wiring.spz2bp
```

### 尾料回放双完工启动

`paired_tail_start` 与 `mask-paired-tail`、`join-oriented-halves` 和 `replay-paired-tail` 合用。批次开关仍为 `1700930`。闭包完成 `1700765=1` 后，掩码支路等 1860 tick。主控半形就绪 `1701279=1` 后，拼接支路等 1032 tick。两路分别计时，各自覆盖组合稳定和尾料板复位。两路都到时后，启动板拉高 `1701194`。

换单或换向时，将批次开关置 `0` 并撤销上一轮半形就绪。保持复位至少 384 tick，再启动下一轮。从半形就绪起保持半形成品和切向不变，直到按尾料接口等满采样时间并读到 `1701197=1`。

```bash
python -m shapez2_tmam.circuits.compiler_backend.paired_tail_start \
  --circuits shapez2_tmam/blueprints/验收/电路/双半形 \
  --halves-ready 1701279 --channel-base 1701280 \
  --output paired-tail-start.spz2bp
```

### 稳定后按地址确认并提交状态

`confirmed_call.build` 复用组合状态板。每轮先保持旧状态和输入。`opcode` 为空则直接进入下一状态计算，非空则锁存待写地址。旧同址确认撤去后，控制器发布 `request_address`。发布期间保持该地址的六字段，写入端回报对应整数地址并保持到请求撤去。整数地址 `0` 可用。

控制器收到匹配确认后撤去请求，保持旧状态直到下一状态稳定，然后同拍提交所有字段。紧柱样件的输入等待为 3360 信号 tick，下一状态等待为 1488 tick。`enable=0` 保持至少 48 tick 以清空请求并恢复两项初值。

紧柱样件配合 `dense-column-input`、`dense-column-packet`、`dense-column-advance-phase` 和 `dense-column-advance-level` 使用。主控在 `1701480` 提供待写地址，在 `1701481` 回报写入的整数地址，请求地址在 `1701482`。实体写入器的布尔 ACK 需由主控与本笔请求地址配对。

```bash
python -m shapez2_tmam.circuits.compiler_backend.confirmed_call \
  --circuits shapez2_tmam/blueprints/验收/电路/双半形 \
  --address-channel 1701480 --ack-channel 1701481 --request-channel 1701482 \
  --channel-base 1701490 --output dense-confirmed-call.spz2bp
```

### 紧柱接入六字段实体工道

`dense_write_bridge` 将 `dense-confirmed-call` 接到 `mixed_sample` 的提交桥。公开地址与调用器请求相同时，适配板将六字段和地址送到私有频道 `1680001`–`1680007`。槽 `0` 传整数，未用字段传空信号。

适配板在本笔写入请求有效时先观察 ACK 为 `0`，再用同一公开地址确认 ACK 为 `1`。确认地址保持在 `1701481`，直到调用器撤去请求。即使工道先切到下一地址，调用器仍能收到末笔确认。

```bash
python -m shapez2_tmam.circuits.compiler_backend.dense_write_bridge \
  --circuits shapez2_tmam/blueprints/验收/电路/双半形 \
  --channel-base 1701500 --output dense-write-bridge.spz2bp
```

使用通用 `mixed-dynamic` 样件。移除其接口表 `fixture.platforms` 标出的固定订单头和候选字段板，保留提交桥、写入器和存储板。以工道原点计，将适配板、`dense-confirmed-call`、`dense-column-input`、`dense-column-packet`、`dense-column-advance-phase` 和 `dense-column-advance-level` 各自整体平移 `Y+60`，`X` 偏移依次取 `0/30/60/90/120/150`。

将原色单格送入 `1701466`，其余四层为空，设置目的槽 `1701404=0`、暂存槽 `1701405=1`。订单头按工道接口表接入目标、长度、通过位和回放结果。停料令 `1640059=0`，复位时将 `1640030` 和 `1640060` 置 `0`，等写入相位 `1640001=3` 连续 128 tick。切换订单头和行输入后再置 RUN 和清空确认，并在装方期间保持输入。

| 底层原色与目标 | 工道长度 | 指令顺序 |
| --- | ---: | --- |
| `cr------` | 6 | `14, 10, 4, 1, 4, 2` |
| `Cg------` | 5 | `14, 4, 1, 4, 2` |

离线回放核对了实际写入的六字段。六笔单在末笔确认后放行。第二笔进入相位 `2` 时中断，清空后五笔单从地址 `0` 重启。回放采用板内组合传播和 12 tick 无线延迟，游戏内存储接管见 #72。

### 自动双切向与可选顶格

合装时将同一结果的两组锁存放到一块平台，共用启用和结果接收器。五行接线从 22 块减到 20 块，四列读取从 16 块减到 14 块，双半形预处理从 17 块减到 16 块。全件为 81 块平台、104,188 个建筑，较 86 块版少 10 个无线接收器、多 510 个建筑。频道和采样时刻沿用原接口。

```bash
python -m shapez2_tmam.circuits.compiler_backend.auto_prefix_scan \
  --circuits shapez2_tmam/blueprints/验收/电路 --output auto-prefix-scan.spz2bp
```

合装蓝图已包含切向选择、原层和列材料读取、含晶预处理、五轮闭包和列校验。导入后接目标 `1600000`、可选顶格 `1701575` 和查询列号 `1700873`。固定目标和模式，将启动 `1701581` 保持为 `0` 至少 384 信号 tick，再置 `1`。换目标或模式时重复这一复位流程。

四初值进入 `1701570`–`1701573`，第五层编码进入 `1701574`。`1701575=0` 时闭包照常扫描第五层，置 `1` 时由适配板单独处理第五层支撑，闭包首轮收到空信号。五轮闭包在行编码和预处理均完成后等待 2124 信号 tick 再启动。四列读取器的固定高度使用专用频道 `1701605`，选中列的结果仍由总校验发到 `1700816`。

`1701584=1` 时可读取当前切向 `1700871` 及四列高度 `1700766`–`1700769`。`1701585=1` 表示两次都未找到可用前缀，主控可进入顶针逆推。单层 `CuCuCuCu` 可检查首切成功，`----crP-:--Cucrcr:--CuCuP-` 可检查首切失败后换向成功。`CuP-P-Cu:crcrP-cr:crCuCu--:cr--cr--:--CucrCu` 在普通模式下两切向均失败，在可选顶格模式下首切成功。

## 整厂紧凑重构试点

[整厂不可变硬规则](../../blueprints/整厂约定.md#不可变硬规则)定义成品门槛。试点使用共享 K/G 扫描的行闭包和标志编码各三份。`stream_pack.compile_cell` 在建筑网格内精排一次。`assemble` 按具名边缘端口拼贴，同板以短线连接，跨板只用相邻大板的相向凹口。板缝容量不足时返回对应信号和板号。`stream_verify` 从导出件追原生驱动，包括别名组的全部驱动、门配置、源端口索引、短距配对和紧凑反馈环。

从仓库根目录运行以下命令。`compact_audit` 对当前正式整厂返回退出码 1，表示它未通过紧凑规则。

```bash
python -m shapez2_tmam.circuits.compact_inventory
python -m shapez2_tmam.circuits.compact_audit
python -m shapez2_tmam.circuits.compiler_backend.stream_pack_pilot --output .codex/tmp/deliverables/factory-compact/kg-microcells.spz2bp
```

给最后一条命令增加 `--split` 可让一组元件跨两块相邻大板，覆盖四根 5 格板缝。连同蓝图写出的接口表记录平台坐标、实例矩形及门的位置，`.audit.json` 记录逐板密度、各层利用率、计时与原生接线对账。

| 试排 | 尺寸 | 元件建筑 | 三维 |
|---|---|---:|---:|
| 行闭包 `_spread` | `21×11×3` | 305 | 47.33% |
| 标志编码 `_marks` | `18×12×3` | 217 | 37.35% |
| 三组同板拼贴 | `3×3` 一块 | 1,668 | 20.38% |

单板的 L0/L1/L2 占用分别为 19.53% / 24.80% / 16.80%，线路占格 91.06%。导出后静检约 0.017 秒，132 个运算门及 30 个物理字面量常量与网表对应，核对 252 个门输入和 27 个公开端口。39 对板内短距唯一，零无线。双板试排的四对跨板凹口均通过静态对账。两件试排均为 `Z=[0]`。

复用清单从生产源码的复制循环取份数，从各版逻辑模型取门数、显式常量数和字面量引用数。已追溯列读写、双切向扫描、半形排序、共享 K/G、父帧、叶快照、Pin 列寄存器及两遍验证等 49 个参数化模型，共 8,352 个模型器件，约为正式蓝图 36,404 个计算器件的 22.94%。旧导出件没有完整的方法身份，未追溯部分不计作已核定复用。路线优化和字面量物化可能改变成图器件数。

当前试排的整板密度未达 35% 计算板下限，两种元件均低于 60% 的高密目标。按单板 132 门和 30 个常量外推约需 225 块板，达到 120 块需每板平均至少 304 个计算器件，90 块则需 405 个。实测两模板编译 0.382 秒，单板拼贴及接线 0.009 秒，含导出、静检的总耗时 0.422 秒。按每板都重编两模板直推约 88 秒。按复用后的局部拼贴直推，225 块板约 2 秒，仅覆盖板内拼贴。整厂的跨区连线、汇聚和验证尚无全量计时。本试点只验证分层编译和拼缝，整厂编译 `<30s` 与平台门槛尚待实证。

### 密集查表试点

`stream_dense_cells.lookup_cell` 将一条查表记录的比较门、选择门和两个常量放进 `5×2` 网格。每条窄列共用输入和结果干线，三层之间只在干线端点换层。相同键禁止重复。输出是同一别名组，原生 `Wiring` 同时校验每条记录的门配置、两个输入位置及全部驱动。Pin 列目录使用生产源码的全部 271 条记录，工道地址页复用正式后继表的前 288 条记录。两个核心与 Pin 翻页适配器拼在同一块 `3×3` 平台上。

```bash
python -m shapez2_tmam.circuits.compiler_backend.stream_dense_pilot --output .codex/tmp/deliverables/factory-compact/dense-lookup-3x3.spz2bp
python -m shapez2_tmam.circuits.compact_inventory --native --output .codex/tmp/deliverables/factory-compact/reuse-inventory.json
```

| 实测对象 | 网格或平台 | 建筑数 | 三维利用率 | 线路占格 |
|---|---|---:|---:|---:|
| Pin 材料目录 | `20×52×3` | 2,852 | 91.54% | 62.04% |
| 地址后继页 | `20×52×3` | 2,988 | 95.90% | 61.50% |
| 单板拼贴 | `3×3` | 5,888 | 66.35% | 61.98% |

单板 L0/L1/L2 利用率为 67.54% / 67.88% / 63.63%，装入 2,241 个逻辑门与常量、2 个原生旋转器。编译和导出约 0.16 秒，重新解码后的 `Wiring` 对账约 0.06 秒。试排为 `Z=[0]`，全部 5 个公开端口可用，零全局无线，零未加载导线。密度数据按器件占格计算，跨层件在实际占用的每一层计格。

正式成图中的 36,404 个计算器件已按接口表分到 27 个模块，并按平台内相对坐标、朝向、配置和接线归入 1,033 种原生模板。其中 71 种模板重复出现，共覆盖 5,960 个器件。源码追溯表另列 131 个模型或参数变体，共 14,880 个模型器件。

90 板预算按 S/Pin 尾区、叶端及两遍验证区和其余模块分为 53 / 23 / 14 块。每块列出旧模板实例与实际器件量，另记旧成图切边与通向中继的短距配对数。旧走廊可使同一信号跨板多次，新排布需要重算独立信号数。密集试点适用于共键查表，其他门网的密度、板缝容量和全厂导出耗时由分区实排确定。

### 叶端与两遍验证的生产元件试排

`stream_pack.compile_model_cell` 直接接收生产 `_Netlist`，沿用原模型的反馈禁飞线约束。导出对账按原生端口索引重建网表，同一信号网保留全部驱动。端口位置可用 `(沿边坐标, 建筑层, 朝向)` 指定四个面，省略朝向时输入向西、输出向东。`assemble` 可给平台边缘和元件之间留接线空间。

| 局部试排 | 网格 | 三维利用率 | 线路占格 | 原生对账 |
|---|---|---:|---:|---|
| 三字段叶快照 | `18×16×3` | 28.82% | 93.98% | 通过 |
| 验证器槽位寄存器 | `12×8×3` | 30.21% | 88.51% | 通过 |
| 虚拟槽写回选择 | `14×9×3` | 36.51% | 92.75% | 通过 |

虚拟加工选择组和父帧后半行未在试排网格内接通。槽位寄存器与写回合装的走线在 `write_use_a` 入口中止，完整分区的密度和相位尚未测得。线路预算按整个叶端与两遍验证区计算，基数为生产器件的实际占格，双格虚拟交换器按两格计。

### 固定坐标的三层总线元件

`stream_bus_register.snapshot_register_cell` 从生产叶快照网表生成字段阵，默认放入 15 个 A/B 字段。五条控制线在一端并入三层，每个字段的回授留在自己的层内。`stream_bus_select.slot_select_cell` 共用地址线与发布线，`stream_bus_virtual.operation_cell` 的六路结果与选择阵的数据端逐层对齐。`stream_pack.assemble_placed` 可按固定位置接合原语。相向口落在同一格时，两段线直接相接。

| 元件 | 网格 | L0 / L1 / L2 | 三维利用率 | 线路占格 |
|---|---|---|---:|---:|
| 15 字段叶快照 | `29×13×3` | 79.05% / 80.37% / 81.70% | 80.37% | 91.75% |
| 六槽整数键选择，南口版 | `5×8×3` | 72.50% / 80.00% / 72.50% | 75.00% | 80.00% |
| 全量虚拟加工阵 | `3×6×3` | 100.00% / 83.33% / 77.78% | 87.04% | 68.09% |

15 字段阵有 75 个计算器件，五条控制线的三层直线干线共占 375 格。寄存器阵的线路占格计入分区总量，由查表、加工与其他计算板共同分担 80% 的分区线路预算。

六种加工结果、整数键选择和 15 字段锁存已在一块 `3×3` 上核对七条同格直连。103 个计算器件、186 个门输入与原生 `Wiring` 对账通过，15 个反馈分量没有板内飞线。按 30 个实际 A/B 回授点切边，实测深度 15、所需相宽 90 刻。整块样板密度 22.53%，线路占格 94.86%，分区紧凑审计为失败。

`python -m shapez2_tmam.circuits.compact_audit <蓝图> --scope leaf-success` 核对完整的 9,250 个计算器件，按 23 板、最多 1 块纯走线板、零无线验收。外部时钟和跨区信号须在接口表登记为原生凹口，采样余量用成图的反馈切点复算。

### 两遍验证地址表与叶端释放表

`stream_leaf_tables.build` 将 971 项地址后继和 74 项释放字拼到相邻的两块 `2×4` 平台上。跨板的两处凹口分别传递地址键和第一页的互斥结果。第二页合流后公开 `increment`，同板的释放表独立接收 `release_key` 并发布 `release_lookup`。

```powershell
python -m shapez2_tmam.circuits.compiler_backend.stream_leaf_tables --output .codex/tmp/deliverables/factory-compact/phase2a-production-tables.spz2bp
```

导出时重新解码蓝图，逐项检查 4,180 个门和常量的类型、配置、驱动及四个公开口。随件审计记录两板各层的占格、线路比例及对账耗时。
