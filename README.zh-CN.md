[English](README.md) | 简体中文

# ShapezToolkit

Shapez（异形工厂）一、二代综合工具箱，核心聚焦**二代 TMAM（True Make Anything Machine）**的理论体系、多工具验证、合成算法与游戏内原生蓝图编译。

根目录的 `main.py` 统一管理命令；每个功能目录保存自身的 Python 包、说明和本机数据（不入 Git）。

## 二代 TMAM 核心链路

二代 TMAM 以**理论为核心**，按四层链路贯通“数学证明 → 工程验证 → 求解算法 → 游戏蓝图”：

```text
① 理论核心（唯一数学权威源）
   shapez2_tmam/docs/theory/{zh,en}/ + docs/papers/{zh,en}/   ← 7 篇中英双语论文
   shapez2_tmam/docs/proofs/                                   ← 完整推导与参考卷
        │
        ▼
② 多工具验证（哪个快、哪个强就用哪个）
   Python / Rust  (synthesis/*_audit.py, _*.rs)                ← 有限表穷举、全量核验、反例搜索
   Lean 4         (shapez2_tmam/formal/)                       ← 仅验易藏边界坑的核心纯符号定理
        │
        ▼
③ 合成算法（Python）
   shapez2_tmam/synthesis/                                     ← 物理模型、Solver4/6、构造器与配方导出
        │
        ▼
④ 蓝图编译与游戏内成品
   shapez2_tmam/circuits/                                      ← 算法 → 原生信号门网表 → 实体工道装配
   shapez2_tmam/blueprint_web/                                 ← 蓝图 v1–v5 编解码、版本迁移与网页查看
   shapez2_tmam/blueprints/                                    ← 可直接导入游戏的 .spz2bp 图册与验收
```

二代完整导览见 [shapez2_tmam/README.zh-CN.md](shapez2_tmam/README.zh-CN.md)。

## 按功能查找

| 目录 | 内容 |
|---|---|
| [shapez2_tmam](shapez2_tmam/README.zh-CN.md) | 二代 TMAM：7 篇双语论文与参考证明、Python/Rust/Lean 验证、通用合成器、原生电路蓝图编译器、Mari 参考模型与[蓝图网页工具](shapez2_tmam/blueprint_web/README.md) |
| [shapez1_tmam](shapez1_tmam/README.md) | 一代 TMAM：图形结构拆解、存档电路逐 tick 验证、图形对照库与验证记录 |
| [shapez1_mods](shapez1_mods/README.md) | 一代模组：mod.io 批量下载、本地版本清理与 QQBot 群文件同步 |
| [shapez1_puzzles](shapez1_puzzles/README.md) | 一代谜题：Steam token 获取、谜题下载、本地查询与 CSV 导出 |
| [common](common/README.md) | 本机路径设置、网络请求与原子文件写入等共用代码 |

## 使用入口

核心功能使用 Python 3.10 或更新版本，仅依赖标准库（重排二代论文 PDF 或渲染级联步骤图时需安装可选依赖 `pip install -e ".[docs]"`）。在仓库根目录执行：

```bash
python main.py --help
python main.py tmam2 synth "CuCu----:Cu------" --quadrants 4
python main.py tmam2 blueprint --list
python main.py tmam2 web --decode 蓝图.spz2bp
python main.py tmam2 mari CuCuCuCu
python main.py tmam solve 123
python main.py puzzles show 100
python main.py mods update
```

本机路径在 [common/settings.py](common/settings.py) 中设置；下载的模组、谜题、图形数据库、原始存档、本机凭据与群文件原件均留在本地，不纳入 Git。

## 格式化与静态检查

在仓库根目录运行：

```bash
uvx ruff format main.py
uvx ruff format --check main.py
uvx ruff check --no-cache .
uvx ty check
```

## 高负载作业排队

本机高负载任务（回放、布局搜索、批量生成、Lean 构建与审计、论文重排等）统一通过 `scripts/heavy_queue.py` 按 FIFO 顺序串行排队。**单作业硬超时 5 分钟（300 秒）**，默认启用 Windows 内核 **55% CPU 硬封顶**、子进程 **2 线程上限**，以及**整机 CPU 持续 ≥ 90% 超过 3 秒自动强杀熔断**：

```powershell
python scripts/heavy_queue.py run --name my-job --timeout 300 -- python -u my_task.py
python scripts/heavy_queue.py enqueue --name my-job -- python -u my_task.py
python scripts/heavy_queue.py status
python scripts/heavy_queue.py wait <job_id>
python scripts/heavy_queue.py cancel <job_id> [--kill]
python scripts/heavy_queue.py reap [--dry-run]
```

## 排查长时间运行的任务

在 Windows 上从仓库根目录运行：

```powershell
powershell -NoProfile -File scripts/inspect_task.ps1
powershell -NoProfile -File scripts/inspect_task.ps1 -ProcessId 12345
python -u scripts/trace_python_task.py --log .codex/tmp/scan.log -- -m <module>
```

## 许可证

本项目采用 [MIT 许可证](LICENSE)。
