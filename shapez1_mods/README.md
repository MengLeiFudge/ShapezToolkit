English | [简体中文](README.zh-CN.md)

# Shapez 1 Mods

Batch-syncs Shapez 1 mods from mod.io, cleans up superseded/duplicate local versions, and publishes current packages to a QQ group folder via a local QQBot API.

## Layout

| File / Directory | Purpose |
|---|---|
| [mods.py](mods.py) | `sync_mods`: mod.io listing, downloads, retries, and MD5 verification |
| [mod_library.py](mod_library.py) | `clean_mods`: version cleanup, duplicate detection, and current-mod manifest |
| [mod_publish.py](mod_publish.py) | `publish_mods`: local QQBot group-file publishing client |
| `data/downloads`, `data/catalog`, `data/trash` | Local mod archives, manifests, and retired packages (git-ignored) |

## Commands

Run from the repository root (`download` / `update` read the mod.io API key from `SHAPEZ1_MODIO_API_KEY`):

```bash
python main.py mods update    # Download latest versions from mod.io and sync to QQ group
python main.py mods publish   # Clean local archives and sync to QQ group (offline from mod.io)
python main.py mods download  # Download non-deprecated mods from mod.io
python main.py mods clean     # Organize local archives offline
```

See [README.zh-CN.md](README.zh-CN.md) for retry policies, deprecation rules, and QQBot sync contract.
