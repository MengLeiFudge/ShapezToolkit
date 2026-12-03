English | [简体中文](README.zh-CN.md)

# Shapez 1 Puzzles

Acquires Steam authentication tokens via the local Shapez 1 client, downloads puzzles by ID or shape code, and queries or exports the local puzzle archive to CSV.

## Layout

| File / Directory | Purpose |
|---|---|
| [puzzles.py](puzzles.py) | `refresh_token` and `download_puzzle` |
| [steam_login.cjs](steam_login.cjs) | Headless Electron/Greenworks Steam auth bridge |
| [puzzle_library.py](puzzle_library.py) | Offline `find_puzzles` query and `export_puzzles` CSV export |
| `data/`, `.local/shapez1-token.json` | Local puzzle JSONs, catalogs, and auth credentials (git-ignored) |

## Commands

Run from the repository root (use `--` before shape codes starting with `--`):

```bash
python main.py puzzles token
python main.py puzzles download 123 "Rb--Rb--:CyCrCyCr"
python main.py puzzles download -- "--Rb--Rb:CyCrCyCr"
python main.py puzzles show 100
python main.py puzzles export
```

See [README.zh-CN.md](README.zh-CN.md) for authentication prerequisites and Python API details.
