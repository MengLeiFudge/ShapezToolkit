# 二代蓝图网页工具

离线解析、升级并编辑二代蓝图（`.spz2bp`），最终交付单文件 HTML，双击即用。

阶段 1、2 完成：编解码、版本建档、内容级迁移与 id 目录。阶段 3、4 正在推进，目前已能用 `--build-web` 生成单文件网页，网页里可以做 3D 预览、选中改坐标与旋转换层、放置与删除、撤销重做、冲突检查与导出。

## 命令

从仓库根运行。

| 用途 | 命令 |
|---|---|
| 查看结构与统计 | `python main.py tmam2 web --decode 蓝图.spz2bp` |
| 升级到本机最新版本 | `python main.py tmam2 web --upgrade 蓝图.spz2bp --output-dir 输出目录` |
| 批量核对解析、往返与升级 | `python main.py tmam2 web --verify .codex/sources/blueprints` |
| 从安装版重建 id 目录 | `python main.py tmam2 web --sync-catalog "D:/Steam/steamapps/common/shapez 2"` |
| 生成单文件网页 | `python main.py tmam2 web --build-web`（可加 `--models-source <vortex 仓库>` 重新烘焙模型） |

`--upgrade` 不给 `--output-dir` 时写到输入文件旁的 `upgraded/`，逐文件打印报告行。

## 单文件网页

`web/` 下是网页源码，`python main.py tmam2 web --build-web` 把它们拼成一个可双击的 HTML，默认写到 `.codex/tmp/deliverables/blueprint-viewer.html`，约 2.6 MiB：

| 文件 | 作用 |
|---|---|
| `web/codec.js` | `.spz2bp` 编解码，`DecompressionStream` + `CompressionStream` 就地 gzip |
| `web/migrate.js` | 升级链，逐条对应 `upgrade.py` / `tunnels.py` / `legacy.py`，规则从 `data/migration.json` 内联 |
| `web/render.js` | WebGL2 渲染、轨道相机与拾取 |
| `web/app.js` | 加载、条目列表、属性面板、放置与删除、撤销重做、冲突检查、导出 |
| `web/bake_models.py` | 把 vortex 的 glTF 烘成 20 字节一个顶点的紧凑二进制 |
| `web/build.py` | 拼装单文件 HTML |

建筑模型来自 [shapez-vortex](https://github.com/DontMash/shapez-vortex)（MIT，© 2023 Sören Maschmann），运行时不联网。1.2 才有的岛（`SpaceBelt_*`、`Rail_*`、平台）没有模型，用占位块画出，平台按名字里的尺寸铺格子。

几何尺度只影响显示，导出时坐标仍是原始数据。尺度按引擎来：一个区块等于 20 格（`ChunkVector.ToTileVector` 就是 `x * 20`），平台内建筑坐标是岛本地格坐标，世界位置 = 岛区块坐标 × 20 + 本地坐标按岛旋转（`TileVector.ToGlobal` 即 `transform.Position + Rotate(transform.Rotation)`），层高 1 格。

日常使用时直接打开生成的 HTML。用 `localhost` 调试前，先确认 `8765` 上是否已有本项目的预览，有就复用。临时启动的预览在前台运行，调试结束后按 `Ctrl+C` 退出。

打开对话框的起始目录：浏览器的 `<input type=file>` 不允许指定目录，页面改用文件系统访问 API。第一次点「打开蓝图」会先让你选一次蓝图目录，之后每次打开都停在那里；目录句柄存在 IndexedDB 里，`file://` 下浏览器禁用 IndexedDB 时只在本次会话内有效。页头还有一个「蓝图文件夹」按钮可以随时改。

## id 目录

`catalog.py` 从本机安装版的 `resources.assets` 抽出明文 id，再按 1.2 的工厂命名规则生成轨道、太空带、太空管与升降段的 id，结果写在 `data/buildings.json`。升级时用它核对每条 `T`，解析不到的 id 在报告里单列。

压缩过的 addressable bundle 里的定义扫不到，要补全得引 UnityPy 解包。建筑与 id 的变化细节见[建筑变化与迁移规则](建筑变化与迁移规则.md)。

## 覆盖范围

- 封装 1..5 全部可读。封装 1..4 没有追加数据段，蓝图图标留在 `BP.Icon`；封装 5 起图标作为追加数据写在 base64 之后、`_<长度>$` 之前。
- 升级目标固定为本机最新版：`V = 1138`、封装 5，对应 1.2.0-rc3。
- 升级只改已经确定的部分：`V` 与 `RecommendedVersion`、岛定义改名与轨合并器互换、旧蓝图缺失的岛条目 `Z`、1.2 已取消的 `BinaryVersion`、图标搬进追加数据。
- 0.0.9 的地下隧道改写成 1.2 的三层太空走线（升段 + z=1 太空段 + 降段），位置与方向由入口到出口的轴向位移决定。
- 旧节点网（`Layout_RailNode` / `Layout_SpaceBeltNode` / `Layout_SpacePipeNode`）按 `C` 里的连线换成 1.2 的网格岛；列车生产器补原点偏移；旧岛状态一律清空交给游戏重建。

## 规则来源

`data/migration.json` 的每条规则都来自反编译源码，涉及四类：

| 规则 | 源码 |
|---|---|
| 封装常量与导出公式 | `Game.Core.Blueprint.Serialization.BlueprintFormat`、`BlueprintExporter.Export` |
| 岛定义改名、轨合并器互换、原点偏移 | `Game.Orchestration.GameMigrators` 及其 `IIslandDefinitionIdMigrator` 实现 |
| 图标搬进追加数据 | `BlueprintIconEmbeddedToAppendedV4ToV5FormatMigrator`、`BlueprintLegacyIconDeserializer` |
| 地下隧道改太空走线 | `SpacePathIslandDefinitionFactory`、`SpacePathDefinitionData` 的升降段几何 |
| 建筑与岛状态的字节串分叉 | 各数据序列化器里的 `visitor.Version < GameVersion.X` 判断 |

## 尚未实现

未实现的迁移不会静默通过，升级报告里以 `unsupported` 列出并说明影响：

- 轨道节点 `C` 的 `RailDataSerializer` 布局，语料里没有旧轨道节点样本可对照。
- U 形太空节点（进口与出口同侧）在 1.2 没有对应岛，保留原条目并在报告里指到坐标。
- 三向以上节点按分流生成，流向需实机确认。
