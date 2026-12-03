[English](README.md) | 简体中文

# 二代蓝图网页工具

离线解析、升级并编辑二代蓝图（`.spz2bp`），最终交付单文件 HTML，双击即用。覆盖封装 `1..5`，升级目标为本机最新版 `1.2.0-rc3`（`V = 1138`、封装 5）。

## 命令

从仓库根运行：

| 用途 | 命令 |
|---|---|
| 查看结构与统计 | `python main.py tmam2 web --decode 蓝图.spz2bp` |
| 升级到本机最新版本 | `python main.py tmam2 web --upgrade 蓝图.spz2bp --output-dir 输出目录` |
| 批量核对解析、往返与升级 | `python main.py tmam2 web --verify <目录>` |
| 从安装版重建 id 目录 | `python main.py tmam2 web --sync-catalog "D:/Steam/steamapps/common/shapez 2"` |
| 生成单文件网页 | `python main.py tmam2 web --build-web`（可加 `--models-source <vortex 仓库>` 重新烘焙模型） |

`--upgrade` 不给 `--output-dir` 时写到输入文件旁的 `upgraded/`，逐文件打印报告行。

## 单文件网页（`web/`）

`python main.py tmam2 web --build-web` 将 `web/` 拼装为离线单文件 HTML（默认 `.codex/tmp/deliverables/blueprint-viewer.html`，约 2.6 MiB），支持 WebGL2 3D 预览、选中改坐标与旋转换层、放置与删除、撤销重做、冲突检查与导出：

| 文件 | 作用 |
|---|---|
| `web/codec.js` | `.spz2bp` 编解码，`DecompressionStream` + `CompressionStream` 就地 gzip |
| `web/migrate.js` | 升级链，对应 `upgrade.py` / `tunnels.py` / `legacy.py`，规则从 `data/migration.json` 内联 |
| `web/render.js` | WebGL2 渲染、轨道相机与拾取 |
| `web/app.js` | 加载、条目列表、属性面板、放置与删除、撤销重做、冲突检查、导出 |
| `web/bake_models.py` | 将 [shapez-vortex](https://github.com/DontMash/shapez-vortex)（MIT）glTF 模型烘成紧凑二进制 |
| `web/build.py` | 拼装单文件 HTML |

建筑变化与升级规则细节见 [建筑变化与迁移规则.md](建筑变化与迁移规则.md)；尚未实现的迁移项（旧轨道节点 `RailDataSerializer`、U 形太空节点等）会在报告中明确列为 `unsupported`。
