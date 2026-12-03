English | [简体中文](README.zh-CN.md)

# Common Utilities

Shared infrastructure used across multiple packages in ShapezToolkit:

- [settings.py](settings.py): repository root (`ROOT`), local Shapez 1 Steam install path (`STEAM_GAME_DIR`), and per-feature data/token paths.
- [io.py](io.py): HTTP downloads, checksum verification, and atomic same-directory UTF-8 JSON writes (`save_json`).

Unified CLI entry point: [main.py](../main.py).
