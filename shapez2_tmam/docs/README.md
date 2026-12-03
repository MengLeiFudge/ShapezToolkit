English | [简体中文](README.zh-CN.md)

# Shapez 2 TMAM Theory & Proofs Library

This directory holds Stage 1 (**Theory**) of the Shapez 2 TMAM pipeline: 7 bilingual papers, scope guides, and the complete reference proof volumes.

## Reading by Scope

| Scope | Guide | Summary |
|---|---|---|
| `4q4l` | [4q4l.md](4q4l.md) | Local half-shape criterion, catalog-free Python backward solver |
| `4q5l` | [4q5l.md](4q5l.md) | Complete finite synthesis, Mari comparison, and native 4-frame circuit |
| `6q4l` | [6q4l.md](6q4l.md) | 3-column half-shape criterion, arbitrary-span strips, catalog-free Python solver |
| `6q5l` | [6q5l.md](6q5l.md) | 192 suspended skeletons, stacking reduction, 69,744 half classification, tight 2-pin bound |
| `general` | [general.md](general.md) | Arbitrary $n \times H$ support/cut boundaries, even/odd closure, cascades & $4m$ bounds |

## Subdirectories

| Directory | Contents |
|---|---|
| [papers/](papers/README.md) | 7 bilingual theory papers (A4 PDFs in `en/` and `zh/`) and the PDF build script |
| [theory/](theory/README.md) | Bilingual Markdown sources (`en/` and `zh/`), paper index, and typesetting rules |
| [proofs/](proofs/README.md) | 9 Chinese reference proof volumes (covering theory, circuits, and external sources) + [sources.json](proofs/sources.json) mapping |
| `assets/` | Diagrams (SVG / PNG) and long shape-code text assets referenced by proofs and examples |

Start with [papers/README.md](papers/README.md) for the main research roadmap, or return to [shapez2_tmam/README.md](../README.md) for code and blueprints.
