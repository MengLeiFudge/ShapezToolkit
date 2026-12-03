[English](README.md) | 简体中文

# 公共代码

这里仅放多个功能共用的代码。具体业务程序、数据与文档放在对应功能目录。

- [settings.py](settings.py)：本机路径。`ROOT` 指向工具箱根目录，`STEAM_GAME_DIR` 指向一代游戏安装位置；模组、谜题和 token 默认放在各自功能目录。
- [io.py](io.py)：网络请求、下载校验与 JSON 文件写入，由模组和谜题程序共用。

统一入口仍是根目录的 [main.py](../main.py)。在 IDE 中配置此入口和命令参数即可。
