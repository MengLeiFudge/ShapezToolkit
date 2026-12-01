"""将二代 TMAM 理论 Markdown 编译为学术论文式 A4 PDF（基于 Typst 排版引擎）。"""

from __future__ import annotations

import argparse
import json
import posixpath
import re
import sys
from collections.abc import Callable
from functools import partial
from pathlib import Path

import typst

ROOT = Path(__file__).resolve().parent
THEORY_DIR = ROOT.parent / "theory"
REPO_BLOB_BASE = "https://github.com/MengLeiFudge/ShapezToolkit/blob/master"
ZH_PAPER_TITLES = (
    ("01-model-and-stability", "I", "一", "游戏物理规则与求解器底座"),
    ("02-four-quadrants", "II", "二", "方形全图形：4分4层、4分5层与任意层"),
    ("03-six-quadrants-4l", "III", "三", "六边形普通模式（6分4层）：三列释放与无目录求解"),
    ("04-six-quadrants-5l", "IV", "四", "六边形五层（6分5层）：悬空无针环与完整判定"),
    ("05-general-synthesis", "V", "五", "任意象限与任意层总纲：全景地图与通用框架"),
    ("06-wide-frontiers", "VI", "六", "任意宽度的深水区：四层条带、五层绕环与六层外柱"),
    ("07-cascades-and-bounds", "VII", "七", "极限机制与操作下界奇观"),
)
EN_PAPER_TITLES = (
    ("01-model-and-stability", "I", "一", "Model-Invariants-and-Stability"),
    ("02-four-quadrants", "II", "二", "Four-Quadrant-Synthesis"),
    ("03-six-quadrants-4l", "III", "三", "Six-Quadrant-Four-Layer-Synthesis"),
    ("04-six-quadrants-5l", "IV", "四", "Six-Quadrant-Five-Layer-Synthesis"),
    ("05-general-synthesis", "V", "五", "General-Quadrant-Height-Synthesis"),
    ("06-wide-frontiers", "VI", "六", "Wide-Frontiers-Strips-Rings-and-Outer-Columns"),
    ("07-cascades-and-bounds", "VII", "七", "Cascades-and-Operation-Lower-Bounds"),
)
PAPERS = {
    "zh": {
        f"{stem}.md": (f"TMAM理论{roman}-{zh}.pdf", f"Shapez 2 TMAM 图解与算法系列 · 第{number}篇")
        for stem, roman, number, zh in ZH_PAPER_TITLES
    },
    "en": {
        f"{stem}.md": (f"TMAM-Theory-{roman}-{en}.pdf", f"Shapez 2 TMAM Formal Theory Series · Paper {roman}")
        for stem, roman, _, en in EN_PAPER_TITLES
    },
}

LATEX_SYMBOLS: tuple[tuple[str, str], ...] = (
    (r"\Longleftrightarrow", "⇔"),
    (r"\Leftrightarrow", "⇔"),
    (r"\Longrightarrow", "⇒"),
    (r"\Longleftarrow", "⇐"),
    (r"\leftrightarrow", "↔"),
    (r"\rightarrow", "→"),
    (r"\leftarrow", "←"),
    (r"\subseteq", "⊆"),
    (r"\subsetneq", "⊊"),
    (r"\supseteq", "⊇"),
    (r"\setminus", "∖"),
    (r"\varnothing", "∅"),
    (r"\emptyset", "∅"),
    (r"\varepsilon", "ε"),
    (r"\varphi", "φ"),
    (r"\implies", "⇒"),
    (r"\Rightarrow", "⇒"),
    (r"\Leftarrow", "⇐"),
    (r"\mapsto", "↦"),
    (r"\notin", "∉"),
    (r"\subset", "⊂"),
    (r"\supset", "⊃"),
    (r"\forall", "∀"),
    (r"\exists", "∃"),
    (r"\lfloor", "⌊"),
    (r"\rfloor", "⌋"),
    (r"\lceil", "⌈"),
    (r"\rceil", "⌉"),
    (r"\langle", "⟨"),
    (r"\rangle", "⟩"),
    (r"\cdots", "⋯"),
    (r"\ldots", "…"),
    (r"\vdots", "⋮"),
    (r"\dots", "…"),
    (r"\times", "×"),
    (r"\cdot", "·"),
    (r"\simeq", "≃"),
    (r"\approx", "≈"),
    (r"\equiv", "≡"),
    (r"\cong", "≅"),
    (r"\propto", "∝"),
    (r"\sim", "∼"),
    (r"\leq", "≤"),
    (r"\geq", "≥"),
    (r"\neq", "≠"),
    (r"\iff", "⇔"),
    (r"\colon", ":"),
    (r"\square", "square.stroked"),
    (r"\mid", "mid(|)"),
    (r"\lvert", "|"),
    (r"\rvert", "|"),
    (r"\bigcup", "union.big"),
    (r"\bigcap", "inter.big"),
    (r"\cap", "∩"),
    (r"\cup", "∪"),
    (r"\neg", "¬"),
    (r"\lnot", "¬"),
    (r"\land", "∧"),
    (r"\lor", "∨"),
    (r"\le", "≤"),
    (r"\ge", "≥"),
    (r"\ne", "≠"),
    (r"\in", "∈"),
    (r"\to", "→"),
    (r"\pm", "±"),
    (r"\infty", "∞"),
    (r"\partial", "∂"),
    (r"\ell", "ℓ"),
    (r"\top", "⊤"),
    (r"\bot", "⊥"),
    (r"\sum", "sum"),
    (r"\prod", "product"),
    (r"\max", "max"),
    (r"\min", "min"),
    (r"\log", "log"),
    (r"\gcd", "gcd"),
    (r"\bmod", "mod"),
    (r"\pmod", "mod"),
    (r"\quad", "quad"),
    (r"\qquad", "wide"),
    (r"\,", "thin"),
    (r"\;", "med"),
    (r"\!", ""),
    (r"\alpha", "α"),
    (r"\beta", "β"),
    (r"\gamma", "γ"),
    (r"\Gamma", "Γ"),
    (r"\delta", "δ"),
    (r"\Delta", "Δ"),
    (r"\epsilon", "ε"),
    (r"\zeta", "ζ"),
    (r"\eta", "η"),
    (r"\theta", "θ"),
    (r"\Theta", "Θ"),
    (r"\kappa", "κ"),
    (r"\lambda", "λ"),
    (r"\Lambda", "Λ"),
    (r"\mu", "μ"),
    (r"\nu", "ν"),
    (r"\xi", "ξ"),
    (r"\Xi", "Ξ"),
    (r"\pi", "π"),
    (r"\Pi", "Π"),
    (r"\rho", "ρ"),
    (r"\sigma", "σ"),
    (r"\Sigma", "Σ"),
    (r"\tau", "τ"),
    (r"\upsilon", "υ"),
    (r"\Upsilon", "Υ"),
    (r"\phi", "φ"),
    (r"\Phi", "Φ"),
    (r"\chi", "χ"),
    (r"\psi", "ψ"),
    (r"\Psi", "Ψ"),
    (r"\omega", "ω"),
    (r"\Omega", "Ω"),
)

TYPST_MATH_KEYWORDS: frozenset[str] = frozenset(
    {
        "cal",
        "bb",
        "bold",
        "binom",
        "sqrt",
        "overline",
        "hat",
        "tilde",
        "cases",
        "sum",
        "product",
        "max",
        "min",
        "log",
        "gcd",
        "mod",
        "quad",
        "wide",
        "thin",
        "med",
        "space",
        "mid",
        "union",
        "inter",
        "big",
        "square",
        "stroked",
    }
)

THM_PLAIN_RE = re.compile(r"^\*\*(定理|引理|命题|推论|猜想)\s*([^。：:*]*)[。：:]\*\*\s*(.*)$", re.DOTALL)
THM_DEF_RE = re.compile(r"^\*\*(定义|公理|性质|反例|例|注记|注|约定)\s*([^。：:*]*)[。：:]\*\*\s*(.*)$", re.DOTALL)
PROOF_START_RE = re.compile(r"^\*\*(构造与证明|制造凭据|证明思路|证明)([^*。：:]*)[。：:]\*\*\s*(.*)$", re.DOTALL)
EN_THM_PLAIN_RE = re.compile(r"^\*\*(Theorem|Lemma|Proposition|Corollary|Conjecture)\b([^*]*?)[.:]?\*\*\s*(.*)$")
EN_THM_DEF_RE = re.compile(
    r"^\*\*(Definition|Axiom|Property|Counterexample|Example|Remark|Note|Convention)\b([^*]*?)[.:]?\*\*\s*(.*)$"
)
EN_PROOF_START_RE = re.compile(
    r"^\*\*(Construction and Proof|Manufacturing Certificate|Proof)\b([^*]*?)[.:]?\*\*\s*(.*)$"
)
EN_REFERENCES_RE = re.compile(r"^(References|Sources|Proof Volume Index)\b", re.IGNORECASE)
EN_QED_RE = re.compile(r"\s*(?:\bQ\.E\.D\.|\bThis completes the proof\.|\$\\square\$\.?|□\.?)$", re.IGNORECASE)
ZH_QED_RE = re.compile(r"\s*(?:证毕。?|\$\\square\$|□)$")


def _extract_paired(text: str, start: int, open_ch: str, close_ch: str) -> tuple[str, int] | None:
    """从 start 处的左定界符提取配对内容及结束下标。"""
    if start >= len(text) or text[start] != open_ch:
        return None
    depth = 0
    idx = start
    while idx < len(text):
        ch = text[idx]
        if ch == "\\" and idx + 1 < len(text):
            idx += 2
            continue
        if ch == open_ch:
            depth += 1
        elif ch == close_ch:
            depth -= 1
            if depth == 0:
                return text[start + 1 : idx], idx + 1
        idx += 1
    return None


def _extract_braced(text: str, start: int) -> tuple[str, int] | None:
    """从 start 处的 '{' 提取配对花括号内容及结束下标。"""
    return _extract_paired(text, start, "{", "}")


def _replace_unary_macro(expr: str, macro: str, wrapper: str) -> str:
    """将 \\macro{...} 递归替换为 wrapper(...)。"""
    out: list[str] = []
    i = 0
    needle = "\\" + macro
    while i < len(expr):
        pos = expr.find(needle, i)
        if pos == -1:
            out.append(expr[i:])
            break
        after = pos + len(needle)
        if after < len(expr) and expr[after].isalpha():
            out.append(expr[i:after])
            i = after
            continue
        out.append(expr[i:pos])
        k = after
        while k < len(expr) and expr[k].isspace():
            k += 1
        braced = _extract_braced(expr, k)
        if braced is None:
            out.append(needle)
            i = after
        else:
            inner, nxt = braced
            inner_conv = _convert_math_body(inner)
            if wrapper == "QUOTE":
                escaped = inner.replace("\\", "\\\\").replace('"', '\\"')
                out.append(f' "{escaped}" ')
            else:
                out.append(f" {wrapper}({inner_conv}) ")
            i = nxt
    return "".join(out)


def _replace_binary_macro(expr: str, macro: str, fmt: Callable[[str, str], str]) -> str:
    """将 \\macro{a}{b} 递归替换为 fmt(a_conv, b_conv)。"""
    out: list[str] = []
    i = 0
    needle = "\\" + macro
    while i < len(expr):
        pos = expr.find(needle, i)
        if pos == -1:
            out.append(expr[i:])
            break
        after = pos + len(needle)
        if after < len(expr) and expr[after].isalpha():
            out.append(expr[i:after])
            i = after
            continue
        out.append(expr[i:pos])
        k = after
        while k < len(expr) and expr[k].isspace():
            k += 1
        first = _extract_braced(expr, k)
        if first is None:
            out.append(needle)
            i = after
            continue
        arg1, k2 = first
        while k2 < len(expr) and expr[k2].isspace():
            k2 += 1
        second = _extract_braced(expr, k2)
        if second is None:
            out.append(needle)
            i = after
            continue
        arg2, nxt = second
        out.append(fmt(_convert_math_body(arg1), _convert_math_body(arg2)))
        i = nxt
    return "".join(out)


def _replace_scripts(expr: str) -> str:
    """将上下标统一转换为显式括号组 _(...) 与 ^(...)，防止 h_D(q) 或 F^r(X) 把圆括号吸入角标。"""
    out: list[str] = []
    i = 0
    while i < len(expr):
        ch = expr[i]
        if ch == "\\" and i + 1 < len(expr):
            out.append(expr[i : i + 2])
            i += 2
            continue
        if ch in ("_", "^"):
            k = i + 1
            while k < len(expr) and expr[k].isspace():
                k += 1
            if k >= len(expr):
                out.append(ch)
                break
            if expr[k] == "{":
                paired = _extract_paired(expr, k, "{", "}")
                if paired is not None:
                    inner, nxt = paired
                    out.append(f"{ch}({_convert_math_body(inner)})")
                    i = nxt
                    continue
            elif expr[k] == "(":
                paired = _extract_paired(expr, k, "(", ")")
                if paired is not None:
                    inner, nxt = paired
                    out.append(f"{ch}({_convert_math_body(inner)})")
                    i = nxt
                    continue
            elif expr.startswith("@@TXT", k):
                end_tok = expr.find("@@", k + 5)
                if end_tok != -1:
                    nxt = end_tok + 2
                    out.append(f"{ch}({expr[k:nxt]})")
                    i = nxt
                    continue
            elif expr[k] == "\\" and k + 1 < len(expr):
                m = k + 1
                if expr[m].isalpha():
                    while m < len(expr) and expr[m].isalpha():
                        m += 1
                else:
                    m += 1
                inner_c = _convert_math_body(expr[k:m])
                out.append(f"{ch}({inner_c})")
                i = m
                continue
            else:
                out.append(f"{ch}({expr[k]})")
                i = k + 1
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _escape_top_level_commas(s: str) -> str:
    """在 Typst cases(...) 单行内部将顶层逗号转义为 \\,，保留括号内部的函数参数逗号。"""
    out: list[str] = []
    depth = 0
    in_quote = False
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s):
            out.append(s[i : i + 2])
            i += 2
            continue
        if ch == '"':
            in_quote = not in_quote
            out.append(ch)
            i += 1
            continue
        if not in_quote:
            if ch in ("(", "[", "{"):
                depth += 1
            elif ch in (")", "]", "}") and depth > 0:
                depth -= 1
            elif ch == "," and depth == 0:
                out.append(r"\,")
                i += 1
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def _convert_math_body(expr: str) -> str:
    """递归转换数学表达式主体，不包裹外层 $ 定界符。"""
    s = expr.strip()

    # 先转换并暂存 \begin{cases}...\end{cases}，避免外层二次转义破坏内部 \/ 与 \,
    cases_slots: list[str] = []

    def _stash_cases(m: re.Match[str]) -> str:
        raw_rows = re.split(r"\\\\", m.group(1))
        conv_rows: list[str] = []
        for row in raw_rows:
            row_s = row.strip()
            if not row_s:
                continue
            parts = row_s.split("&")
            conv_parts = [_escape_top_level_commas(_convert_math_body(p)) for p in parts]
            conv_rows.append(" quad & ".join(conv_parts))
        tok = f"@@CASES{len(cases_slots)}@@"
        cases_slots.append(f"cases({', '.join(conv_rows)})")
        return tok

    s = re.sub(r"\\begin\{cases\}(.*?)\\end\{cases\}", _stash_cases, s, flags=re.DOTALL)
    s = re.sub(r"\\begin\{(aligned|align\*?)\}", "", s)
    s = re.sub(r"\\end\{(aligned|align\*?)\}", "", s)
    s = re.sub(r"\\(?:left|right|[bB]igg?)(?![A-Za-z])", "", s)

    # 先提取文本与算子名宏，保护内部字符不被后续数学替换污染
    text_slots: list[str] = []

    def _stash_quote(kind_expr: str) -> str:
        for macro in ("text", "mathrm", "operatorname", "textbf"):
            out: list[str] = []
            i = 0
            needle = "\\" + macro
            while i < len(kind_expr):
                pos = kind_expr.find(needle, i)
                if pos == -1:
                    out.append(kind_expr[i:])
                    break
                after = pos + len(needle)
                if after < len(kind_expr) and kind_expr[after].isalpha():
                    out.append(kind_expr[i:after])
                    i = after
                    continue
                out.append(kind_expr[i:pos])
                k = after
                while k < len(kind_expr) and kind_expr[k].isspace():
                    k += 1
                braced = _extract_braced(kind_expr, k)
                if braced is None:
                    out.append(needle)
                    i = after
                else:
                    inner, nxt = braced
                    escaped = inner.strip().replace("\\", "\\\\").replace('"', '\\"')
                    token = f"@@TXT{len(text_slots)}@@"
                    if macro == "textbf":
                        text_slots.append(f'bold("{escaped}")')
                    else:
                        text_slots.append(f'"{escaped}"')
                    out.append(token)
                    i = nxt
            kind_expr = "".join(out)
        return kind_expr

    s = _stash_quote(s)
    s = s.replace(r"\{", "@@LBRACE@@").replace(r"\}", "@@RBRACE@@")
    s = s.replace(r"\\", " @@NL@@ ")
    # LaTeX 中的裸 '/' 表示行内斜线，仅 \frac{a}{b} 表示上下分式
    s = s.replace("/", "@@SLASH@@")

    s = _replace_binary_macro(s, "frac", lambda num, den: f"({num}) / ({den})")
    s = _replace_binary_macro(s, "binom", lambda top, bot: f"binom({top}, {bot})")
    s = re.sub(r"\\(mathcal|mathbb|mathbf)\s+([A-Za-z])", lambda m: f"\\{m[1]}{{{m[2]}}}", s)
    for macro, wrapper in (("mathcal", "cal"), ("mathbb", "bb"), ("mathbf", "bold"), ("sqrt", "sqrt"), ("overline", "overline"), ("hat", "hat"), ("tilde", "tilde")):
        s = _replace_unary_macro(s, macro, wrapper)
    s = _replace_scripts(s)

    for latex_cmd, typst_sym in LATEX_SYMBOLS:
        if latex_cmd[-1].isalpha():
            s = re.sub(re.escape(latex_cmd) + r"(?![A-Za-z])", lambda _, r=typst_sym: f" {r} ", s)
        else:
            s = s.replace(latex_cmd, f" {typst_sym} ")

    s = s.replace(r"\ ", " space ")
    # 剩余花括号组转圆括号组
    s = s.replace("{", "(").replace("}", ")")

    # 将 LaTeX 中连写的单字母变量乘积（如 DDD, CC, PP, nH）拆分为单字母，保留占位符与 Typst 关键字
    def _split_juxtaposed_vars(m: re.Match[str]) -> str:
        word = m.group(1)
        if word in TYPST_MATH_KEYWORDS or word.startswith(("TXT", "CASES")) or word in ("LBRACE", "RBRACE", "SLASH", "NL"):
            return word
        return " ".join(word)

    s = re.sub(r"(?<!@)\b([A-Za-z]{2,})\b(?!@)", _split_juxtaposed_vars, s)

    s = s.replace("@@LBRACE@@", "{").replace("@@RBRACE@@", "}")
    s = s.replace("@@SLASH@@", r"\/")
    s = s.replace("@@NL@@", "\\")
    for idx, val in enumerate(text_slots):
        s = s.replace(f"@@TXT{idx}@@", val)
    for idx, val in enumerate(cases_slots):
        s = s.replace(f"@@CASES{idx}@@", val)
    return re.sub(r"[ \t]+", " ", s).strip()


def latex_to_typst_math(expr: str, *, display: bool = False) -> str:
    """将本项目 Markdown 使用的 LaTeX 数学子集转换为 Typst 数学表达式。"""
    s = _convert_math_body(expr)
    return f"$ {s} $" if display else f"${s}$"


def escape_typst_text(text: str) -> str:
    """转义普通散文中的 Typst 敏感语法字符。"""
    text = text.replace("\\n", "")
    out: list[str] = []
    for ch in text:
        if ch in ("\\", "#", "*", "_", "`", "$", "<", ">", "@", "[", "]", "~", ";"):
            out.append("\\" + ch)
        else:
            out.append(ch)
    res = "".join(out)
    res = res.replace("//", "\\/\\/").replace("/*", "\\/\\*")
    return res


def _resolve_pdf_link_url(url: str) -> str | None:
    """将外部 HTTP(S) 链接或理论相对仓库链接解析为可点击的 GitHub Blob URL。"""
    cleaned = url.strip()
    if cleaned.startswith(("http://", "https://")):
        return cleaned
    if cleaned.startswith("../../"):
        path_part, sep, anchor = cleaned.partition("#")
        norm_path = posixpath.normpath(f"shapez2_tmam/docs/theory/zh/{path_part}")
        if norm_path.startswith("shapez2_tmam/"):
            return f"{REPO_BLOB_BASE}/{norm_path}" + (f"#{anchor}" if sep and anchor else "")
    return None


def render_inline(text: str, *, lang: str = "zh") -> str:
    """解析行内代码、公式、粗体与链接，输出 Typst 标记。"""
    tokens: list[str] = []
    i = 0
    n = len(text)
    while i < n:
        # 1. 行内代码 `...`
        if text[i] == "`":
            end = text.find("`", i + 1)
            if end != -1:
                raw_body = text[i + 1 : end]
                escaped = raw_body.replace("\\", "\\\\").replace('"', '\\"')
                tokens.append(f'#raw("{escaped}")')
                i = end + 1
                continue
        # 2. 行内公式 $...$
        if text[i] == "$" and (i + 1 < n and text[i + 1] != "$"):
            end = i + 1
            while end < n:
                if text[end] == "\\" and end + 1 < n:
                    end += 2
                    continue
                if text[end] == "$":
                    break
                end += 1
            if end < n and text[end] == "$":
                math_src = text[i + 1 : end]
                tokens.append(latex_to_typst_math(math_src, display=False))
                i = end + 1
                continue
        # 3. 粗体 **...**
        if text.startswith("**", i):
            end = text.find("**", i + 2)
            if end != -1:
                inner = render_inline(text[i + 2 : end], lang=lang)
                tokens.append(f"#strong[{inner}]")
                i = end + 2
                continue
        # 4. Markdown 链接 [label](url) -> 解析为可点击 GitHub/HTTP 链接，其余退回纯文字
        if text[i] == "[":
            close_b = text.find("]", i + 1)
            if close_b != -1 and close_b + 1 < n and text[close_b + 1] == "(":
                close_p = text.find(")", close_b + 2)
                if close_p != -1:
                    label = text[i + 1 : close_b]
                    raw_url = text[close_b + 2 : close_p]
                    target_url = _resolve_pdf_link_url(raw_url)
                    rendered_label = render_inline(label, lang=lang)
                    if target_url:
                        escaped_url = target_url.replace("\\", "\\\\").replace('"', '\\"')
                        tokens.append(f'#link("{escaped_url}")[#text(fill: rgb("#1D4ED8"))[{rendered_label}]]')
                    else:
                        tokens.append(rendered_label)
                    i = close_p + 1
                    continue
        # 5. 普通文本片段
        nxt = i + 1
        while nxt < n and text[nxt] not in ("`", "$", "*", "["):
            nxt += 1
        tokens.append(escape_typst_text(text[i:nxt]))
        i = nxt
    if lang == "en":
        return "".join(tokens)

    out: list[str] = []
    cjk_close = "，。；：！？、）》」』】”’"
    cjk_open = "（《「『【“‘"
    for tok in tokens:
        if out and tok:
            prev = out[-1]
            if prev:
                if (
                    prev.endswith("$") and "\u4e00" <= tok[0] <= "\u9fff"
                ) or (
                    tok.startswith("$") and "\u4e00" <= prev[-1] <= "\u9fff"
                ):
                    out.append(" ")
                elif (prev.endswith("$") or prev.startswith(("#raw(", "#link("))) and tok[0] in cjk_close:
                    out.append("\u2060")
                elif prev[-1] in cjk_open and (tok.startswith(("$", "#raw(", "#link("))):
                    out.append("\u2060")
        out.append(tok)
    return "".join(out)


def _strip_heading_number(title: str) -> str:
    """移除标题前手工填写的 '1.' 或 '2.1' 序号，交由 Typst 统一自动编号。"""
    return re.sub(r"^\d+(?:\.\d+)*\.?\s+", "", title.strip())


def _split_table_row(line: str) -> list[str]:
    """切分 Markdown 表格单行单元格，忽略 $...$ 行内公式与 `...` 行内代码中的竖线 '|'。"""
    s = line.strip()
    if s.startswith("|"):
        s = s[1:]
    if s.endswith("|"):
        s = s[:-1]
    cells: list[str] = []
    cur: list[str] = []
    in_math = False
    in_code = False
    i = 0
    while i < len(s):
        ch = s[i]
        if ch == "\\" and i + 1 < len(s):
            cur.append(s[i : i + 2])
            i += 2
            continue
        if ch == "`" and not in_math:
            in_code = not in_code
            cur.append(ch)
            i += 1
            continue
        if ch == "$" and not in_code:
            in_math = not in_math
            cur.append(ch)
            i += 1
            continue
        if ch == "|" and not in_math and not in_code:
            cells.append("".join(cur).strip())
            cur = []
            i += 1
            continue
        cur.append(ch)
        i += 1
    cells.append("".join(cur).strip())
    return cells


def _table_visible_text(cell: str) -> str:
    """提取表格单元格用于宽度估算的可读文本，剥离 Markdown 链接 URL 与格式标记。"""
    text = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", cell.strip())
    return text.replace("`", "").replace("**", "")


def _render_table(rows: list[list[str]], lang: str) -> str:
    """将 Markdown 表格渲染为学术三线表（booktabs 风格）。"""
    if not rows:
        return ""
    ncols = max(len(r) for r in rows)
    norm_rows = [r + [""] * (ncols - len(r)) for r in rows]
    vis_rows = [[_table_visible_text(r[c]) for c in range(ncols)] for r in norm_rows]
    max_lens = [max(len(r[c]) for r in vis_rows) for c in range(ncols)]
    max_tokens = [
        max((max((len(tok) for tok in r[c].split()), default=0) for r in vis_rows), default=0)
        for c in range(ncols)
    ]
    # 短列与长不可断标识符列使用 auto，防止代码标识符被 1fr 挤压溢出；宽文本列使用 1fr
    col_specs: list[str] = []
    align_specs: list[str] = []
    for c_idx, (max_len, max_tok) in enumerate(zip(max_lens, max_tokens)):
        is_unbroken_id = max_tok >= 18 and max_len <= 38
        is_short_trail = ncols == 3 and c_idx == 2 and max_tok <= 18 and max_len <= 24 and max_lens[1] >= 12
        if ncols >= 4 or max_len <= 16 or is_unbroken_id or is_short_trail:
            col_specs.append("auto")
        else:
            col_specs.append("1fr")
        align_specs.append("center" if max_len <= 8 else "left")
    if ncols <= 3 and all(spec == "auto" for spec in col_specs):
        # 保留 1 个最宽文本列为 1fr，使紧凑 2/3 列表格仍铺满版芯
        prose_col = max(range(ncols), key=lambda c: max_lens[c] - max_tokens[c])
        col_specs[prose_col] = "1fr"

    breakable = "false" if len(norm_rows) <= 9 else "true"
    lines = [
        f"#table-fig({breakable}, figure(",
        "  kind: table,",
        "  supplement: none,",
        "  table(",
        f"    columns: ({', '.join(col_specs)}),",
        f"    align: ({', '.join(align_specs)}),",
        "    inset: (x: 7pt, y: 5.5pt),",
        "    stroke: none,",
        "    table.hline(stroke: 1.0pt + black),",
    ]
    header_cells = ", ".join(f"[#strong[{render_inline(cell, lang=lang)}]]" for cell in norm_rows[0])
    lines.append(f"    table.header({header_cells}),")
    lines.append("    table.hline(stroke: 0.5pt + black),")
    for row in norm_rows[1:]:
        body_cells = ", ".join(f"[{render_inline(cell, lang=lang)}]" for cell in row)
        lines.append(f"    {body_cells},")
    lines.append("    table.hline(stroke: 1.0pt + black),")
    lines.append("  )")
    lines.append("))")
    return "\n".join(lines)


_BOND_COLOR = 'rgb("#334155")'

# 仅表达来源的配色（与物理粘连完全解耦；兼容 1..6 与 new）
_SOURCE_STYLES: dict[str, tuple[str, str, str]] = {
    "1": ('rgb("#DBEAFE")', '0.8pt + rgb("#3B82F6")', 'rgb("#1E3A8A")'),     # 来源 1 / 单输入 / 左下料：浅蓝
    "2": ('rgb("#FEF3C7")', '0.8pt + rgb("#D97706")', 'rgb("#92400E")'),     # 来源 2 / 右输入 / 右上料：浅橙
    "3": ('rgb("#DCFCE7")', '0.8pt + rgb("#16A34A")', 'rgb("#14532D")'),     # 新生成 / 来源 3：浅绿
    "new": ('rgb("#DCFCE7")', '0.8pt + rgb("#16A34A")', 'rgb("#14532D")'),
    "4": ('rgb("#F3E8FF")', '0.8pt + rgb("#9333EA")', 'rgb("#581C87")'),
    "5": ('rgb("#FCE7F3")', '0.8pt + rgb("#DB2777")', 'rgb("#831843")'),
    "6": ('rgb("#CCFBF1")', '0.8pt + rgb("#0D9488")', 'rgb("#115E59")'),
}


def _shapegrid_cell_style(token: str) -> tuple[str, str, str, str, str, str]:
    """解析格位，返回 (kind, fill, stroke, text_color, display_label, used_key)。

    kind ∈ {'.', 'N', 'C', 'P', 'X', '?'}；浅底色仅标来源，物理粘连由深灰连桥自动计算。
    """
    raw = token.strip()
    alert = "!" in raw and len(raw) > 1
    raw = raw.replace("!", "")

    src: str | None = None
    if "@" in raw:
        base_raw, src_part = raw.split("@", 1)
        if base_raw and src_part:
            raw = base_raw
            src = src_part

    if raw in (".", "--", "_"):
        return (".", 'rgb("#F8FAFC")', '0.45pt + rgb("#CBD5E1")', 'rgb("#94A3B8")', "·", "empty")
    if raw in ("X", "x", "Cx", "cx", "×"):
        return (
            "X",
            'rgb("#FEE2E2")',
            '(paint: rgb("#DC2626"), thickness: 0.85pt, dash: "dashed")',
            'rgb("#991B1B")',
            "×",
            "shatter",
        )
    if raw in ("?", "??"):
        return (
            "?",
            'rgb("#F1F5F9")',
            '(paint: rgb("#64748B"), thickness: 0.75pt, dash: "dotted")',
            'rgb("#475569")',
            "?",
            "unknown",
        )

    if raw in ("*", "A"):
        kind, key = "N", "anchor"
    elif raw in ("M", "N*", "N'"):
        kind, key = "N", "normal_alt"
    elif raw.startswith(("C", "c")):
        kind, key = "C", "crystal"
    elif raw.startswith(("P", "p")):
        kind, key = "P", "pin"
    else:
        kind, key = "N", "normal"

    if src is not None and src in _SOURCE_STYLES:
        fill, stroke, fg = _SOURCE_STYLES[src]
        if alert:
            stroke = '1.25pt + rgb("#DC2626")'
        return (kind, fill, stroke, fg, raw, key)

    fill, stroke, fg = _SOURCE_STYLES["1"]
    if alert:
        stroke = '1.25pt + rgb("#DC2626")'
    return (kind, fill, stroke, fg, raw, key)


def _is_horz_bonded(a_kind: str | None, b_kind: str | None) -> bool:
    """Logic_IsConnected 同层横向粘连：均非空、均非切缝且均非顶针 P。"""
    return a_kind in ("N", "C") and b_kind in ("N", "C")


def _is_vert_bonded(a_kind: str | None, b_kind: str | None) -> bool:
    """Logic_IsConnected 同列竖向粘连：仅两颗晶体 C 之间成立。"""
    return a_kind == "C" and b_kind == "C"


_BADGE_STYLES = {
    "ok": ('rgb("#DCFCE7")', '0.65pt + rgb("#16A34A")', 'rgb("#166534")'),
    "fail": ('rgb("#FEE2E2")', '0.65pt + rgb("#DC2626")', 'rgb("#991B1B")'),
    "warn": ('rgb("#FEF3C7")', '0.65pt + rgb("#D97706")', 'rgb("#92400E")'),
    "info": ('rgb("#DBEAFE")', '0.65pt + rgb("#2563EB")', 'rgb("#1E40AF")'),
}


def _parse_shapegrid_panel(panel_lines: list[str]) -> dict[str, object]:
    """解析单个 shapegrid 面板定义（title/meta/badge/cols/wrap/rows/note）。"""
    title: str | None = None
    meta: str | None = None
    badge: tuple[str, str] | None = None
    note: str | None = None
    cols_spec: list[str] | None = None
    wrap_enabled = True
    rows: list[tuple[str, list[str]]] = []
    for raw_line in panel_lines:
        stripped = raw_line.strip()
        if not stripped:
            continue
        if stripped.startswith("title:"):
            title = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("meta:"):
            meta = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("badge:"):
            bval = stripped.split(":", 1)[1].strip()
            parts = bval.split(None, 1)
            bkind = parts[0].lower() if parts and parts[0].lower() in _BADGE_STYLES else "info"
            blabel = parts[1] if len(parts) == 2 else bval
            badge = (bkind, blabel)
        elif stripped.startswith("note:"):
            note = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("wrap:"):
            wrap_enabled = stripped.split(":", 1)[1].strip().lower() not in ("off", "false", "no", "none")
        elif stripped.startswith("cols:"):
            cval = stripped.split(":", 1)[1].strip()
            cols_spec = [] if cval.lower() == "none" else cval.split()
        elif ":" in stripped:
            label_part, cells_part = stripped.split(":", 1)
            rows.append((label_part.strip(), cells_part.split()))
        else:
            rows.append(("", stripped.split()))
    return {
        "title": title,
        "meta": meta,
        "badge": badge,
        "note": note,
        "cols": cols_spec,
        "wrap": wrap_enabled,
        "rows": rows,
    }


def _render_shapegrid_panel(
    panel: dict[str, object],
    *,
    inline: object,
    cell_w: float,
    cell_h: float,
    seam_w: float,
    lbl_w: float,
    gutter: float,
    bridge_thick: float,
    col_hdr_sz: str,
    row_lbl_sz: str,
    cell_txt_sz: str,
    title_sz: str,
    note_sz: str,
    panel_pad: str,
    panel_extra_w: float,
    use_block: bool,
    used_keys: set[str],
    used_seam_ref: list[bool],
) -> tuple[str, float]:
    """渲染单个 shapegrid 面板，返回 (typst_expr, est_width)。"""
    rows: list[tuple[str, list[str]]] = panel["rows"]  # type: ignore[index]
    cols_spec: list[str] | None = panel["cols"]  # type: ignore[index]
    wrap_enabled = bool(panel.get("wrap", True))

    parsed_rows: list[list[tuple[str, str, str, str, str, str] | None]] = []
    for _, rtoks in rows:
        prow: list[tuple[str, str, str, str, str, str] | None] = []
        for rtok in rtoks:
            if rtok == "|":
                prow.append(None)
            else:
                prow.append(_shapegrid_cell_style(rtok))
        parsed_rows.append(prow)

    template_tokens = cols_spec if cols_spec else rows[0][1]
    if not template_tokens:
        template_tokens = rows[0][1]
    has_row_label = any(lbl for lbl, _ in rows)
    has_seam_col = "|" in template_tokens

    col_widths: list[str] = []
    est_grid_w = 0.0
    if has_row_label:
        col_widths.append(f"{lbl_w}pt")
        est_grid_w += lbl_w
    for tok in template_tokens:
        if tok == "|":
            col_widths.append(f"{seam_w}pt")
            est_grid_w += seam_w
            used_seam_ref[0] = True
        else:
            col_widths.append(f"{cell_w}pt")
            est_grid_w += cell_w

    grid_cells: list[str] = []
    if cols_spec:
        if has_row_label:
            grid_cells.append("[]")
        for ctok in cols_spec:
            if ctok == "|":
                grid_cells.append(
                    f'[#box(width: {seam_w}pt, height: 10pt)[#align(center)[#line(angle: 90deg, length: 10pt, stroke: (paint: rgb("#DC2626"), thickness: 0.9pt, dash: "dashed"))]]]'
                )
            else:
                grid_cells.append(
                    f'[#align(center + bottom)[#text(size: {col_hdr_sz}, fill: rgb("#64748B"))[{escape_typst_text(ctok)}]]]'
                )

    for r_idx, ((rlabel, rtoks), prow) in enumerate(zip(rows, parsed_rows)):
        if has_row_label:
            grid_cells.append(
                f'[#box(width: {lbl_w}pt, height: {cell_h}pt, inset: (right: 3.0pt))'
                f'[#align(right + horizon)[#text(size: {row_lbl_sz}, fill: rgb("#64748B"), weight: "bold")[{escape_typst_text(rlabel)}]]]]'
            )
        n_data_cols = len(prow)
        wrap_bonded = (
            wrap_enabled
            and not has_seam_col
            and n_data_cols >= 3
            and prow[0] is not None
            and prow[-1] is not None
            and _is_horz_bonded(prow[0][0], prow[-1][0])
        )
        for c_idx, cell_style in enumerate(prow):
            if cell_style is None:
                used_seam_ref[0] = True
                grid_cells.append(
                    f'[#box(width: {seam_w}pt, height: {cell_h}pt)[#align(center)[#line(angle: 90deg, length: {cell_h}pt, stroke: (paint: rgb("#DC2626"), thickness: 1pt, dash: "dashed"))]]]'
                )
                continue
            kind, fill, stroke, fg, disp, key = cell_style
            used_keys.add(key)
            bridges = ""
            # 1. 同层右邻水平连桥（左右外缘轻贴 0.8pt 边框，不遮盖格子边线）
            if c_idx + 1 < n_data_cols and prow[c_idx + 1] is not None and _is_horz_bonded(kind, prow[c_idx + 1][0]):
                bridges += (
                    f'#place(right + horizon, dx: {gutter - 0.3:.1f}pt)'
                    f'[#rect(width: {gutter - 0.6:.1f}pt, height: {bridge_thick:.1f}pt, fill: {_BOND_COLOR})]'
                )
            # 2. 首尾象限 q0 <-> q(n-1) 同层环接短伸出桥
            if wrap_bonded and c_idx == 0:
                bridges += (
                    f'#place(left + horizon, dx: -2.4pt)'
                    f'[#rect(width: 2.1pt, height: {bridge_thick:.1f}pt, fill: {_BOND_COLOR})]'
                )
            if wrap_bonded and c_idx == n_data_cols - 1:
                bridges += (
                    f'#place(right + horizon, dx: 2.4pt)'
                    f'[#rect(width: 2.1pt, height: {bridge_thick:.1f}pt, fill: {_BOND_COLOR})]'
                )
            # 3. 同列下邻晶体 C-C 竖直连桥
            if (
                r_idx + 1 < len(parsed_rows)
                and c_idx < len(parsed_rows[r_idx + 1])
                and parsed_rows[r_idx + 1][c_idx] is not None
                and _is_vert_bonded(kind, parsed_rows[r_idx + 1][c_idx][0])  # type: ignore[index]
            ):
                bridges += (
                    f'#place(bottom + center, dy: {gutter - 0.3:.1f}pt)'
                    f'[#rect(width: {bridge_thick:.1f}pt, height: {gutter - 0.6:.1f}pt, fill: {_BOND_COLOR})]'
                )
            grid_cells.append(
                f'[#box(width: {cell_w}pt, height: {cell_h}pt, fill: {fill}, stroke: {stroke}, radius: 2pt)'
                f'[#align(center + horizon)[#text(size: {cell_txt_sz}, fill: {fg}, weight: "bold")[{escape_typst_text(disp)}]]{bridges}]]'
            )
        if len(rtoks) < len(template_tokens):
            for _ in range(len(template_tokens) - len(rtoks)):
                grid_cells.append("[]")

    badge_info = panel["badge"]  # type: ignore[index]
    badge_part = ""
    if badge_info is not None:
        bkind, blabel = badge_info  # type: ignore[misc]
        bfill, bstroke, bfg = _BADGE_STYLES[str(bkind)]
        badge_part = (
            f'  #box(inset: (x: 5pt, y: 1.5pt), radius: 2pt, fill: {bfill}, stroke: {bstroke})['
            f'#text(size: 7pt, weight: "bold", fill: {bfg})[{inline(str(blabel))}]]\n  #v(0.2em)\n'  # type: ignore[operator]
        )
    title_part = (
        f'  #text(size: {title_sz}, weight: "bold", fill: rgb("#1E293B"))[{inline(str(panel["title"]))}]\n  #v(2.5pt)\n'  # type: ignore[operator]
        if panel["title"]
        else ""
    )
    meta_val = panel.get("meta")
    meta_part = (
        f'  #box(inset: (x: 4.5pt, y: 1.3pt), radius: 2pt, fill: rgb("#F1F5F9"), stroke: 0.5pt + rgb("#CBD5E1"))['
        f'#text(size: 6.5pt, weight: "bold", fill: rgb("#475569"))[{inline(str(meta_val))}]]\n  #v(2.5pt)\n'  # type: ignore[operator]
        if meta_val
        else ""
    )
    note_part = (
        f'\n  #v(2.5pt)\n  #text(size: {note_sz}, fill: rgb("#475569"))[{inline(str(panel["note"]))}]'  # type: ignore[operator]
        if panel["note"]
        else ""
    )
    container = "block" if use_block else "box"
    align_head = "#set align(center)\n  " if use_block else ""
    open_tag = (
        f'{container}(inset: ({panel_pad}), fill: white, stroke: 0.55pt + rgb("#CBD5E1"), radius: 3pt)['
        if use_block
        else f'{container}(inset: ({panel_pad}), fill: white, stroke: 0.55pt + rgb("#CBD5E1"), radius: 3pt)[#align(center)['
    )
    close_tag = "]" if use_block else "]]"
    panel_typst = (
        f"{open_tag}\n"
        f"  {align_head}#set par(first-line-indent: 0em, leading: 0.42em, spacing: 0pt)\n"
        f"{badge_part}"
        f"{title_part}"
        f"{meta_part}"
        f'  #grid(columns: ({", ".join(col_widths)}), row-gutter: {gutter}pt, column-gutter: {gutter}pt,\n'
        f'    {", ".join(grid_cells)}\n'
        f"  ){note_part}\n"
        f"{close_tag}"
    )
    est_panel_w = est_grid_w + panel_extra_w + max(len(template_tokens) - 1, 0) * gutter
    return panel_typst, est_panel_w


def _render_shapegrid(code_lines: list[str], lang: str) -> str:
    """将 ```shapegrid 块渲染为来源解耦、自动粘连且自上而下正交连线的向量图。"""
    caption: str | None = None
    fig_width: str | None = None
    fig_meta: str | None = None
    show_legend = False
    items: list[tuple[str, object]] = []
    buf: list[str] = []

    def _flush_panel() -> None:
        nonlocal buf
        if any(line.strip() for line in buf):
            items.append(("panel", _parse_shapegrid_panel(buf)))
        buf = []

    for raw_line in code_lines:
        stripped = raw_line.strip()
        if not items and not buf and stripped.startswith("caption:"):
            caption = stripped.split(":", 1)[1].strip()
            continue
        if not items and not buf and stripped.startswith("width:"):
            fig_width = stripped.split(":", 1)[1].strip()
            continue
        if not items and not buf and stripped.startswith("meta:"):
            fig_meta = stripped.split(":", 1)[1].strip()
            continue
        if not items and not buf and stripped.startswith("legend:"):
            show_legend = stripped.split(":", 1)[1].strip().lower() in ("on", "true", "yes")
            continue
        if stripped == "---":
            _flush_panel()
            continue
        if stripped == "+++":
            _flush_panel()
            items.append(("plus", ""))
            continue
        if stripped.startswith(("VVV", "vvv")) and (len(stripped) == 3 or stripped[3] in (" ", ":", "\t")):
            _flush_panel()
            dlabel = stripped[3:].lstrip(": ").strip()
            if "|" in dlabel:
                items.append(("down_multi", [part.strip() for part in dlabel.split("|")]))
            else:
                items.append(("down", dlabel))
            continue
        if stripped.lower().startswith("merge") and (len(stripped) == 5 or stripped[5] in (" ", ":", "\t")):
            _flush_panel()
            mlabel = stripped[5:].lstrip(": ").strip()
            items.append(("merge", mlabel))
            continue
        if stripped.lower().startswith("split") and (len(stripped) == 5 or stripped[5] in (" ", ":", "\t")):
            _flush_panel()
            slabel = stripped[5:].lstrip(": ").strip()
            items.append(("split", [part.strip() for part in slabel.split("|")]))
            continue
        if stripped.lower().startswith("xmerge") and (len(stripped) == 6 or stripped[6] in (" ", ":", "\t")):
            _flush_panel()
            xlabel = stripped[6:].lstrip(": ").strip()
            xparts = [part.strip() for part in xlabel.split("|")]
            if len(xparts) == 1:
                xparts = [xparts[0], xparts[0]]
            items.append(("xmerge", xparts[:2]))
            continue
        if stripped.startswith("===>"):
            _flush_panel()
            items.append(("arrow", stripped[4:].strip()))
            continue
        buf.append(raw_line)
    _flush_panel()

    if not items:
        return ""

    inline = partial(render_inline, lang=lang)
    used_keys: set[str] = set()
    used_seam_ref = [False]
    fig_meta_typst = (
        f'  #align(right)[#box(inset: (x: 5pt, y: 1.5pt), radius: 2pt, fill: rgb("#F1F5F9"), stroke: 0.5pt + rgb("#CBD5E1"))['
        f'#text(size: 6.9pt, weight: "bold", fill: rgb("#334155"))[{inline(fig_meta)}]]]'
        if fig_meta
        else ""
    )

    # 按行间连接符（down/down_multi/merge/split/xmerge）分隔水平段落
    segments: list[list[tuple[str, object]]] = [[]]
    row_conns: list[tuple[str, object]] = []
    for it_kind, it_payload in items:
        if it_kind in ("down", "down_multi", "merge", "split", "xmerge"):
            row_conns.append((it_kind, it_payload))
            segments.append([])
        else:
            segments[-1].append((it_kind, it_payload))

    has_vertical_flow = bool(row_conns) and not any(
        k in ("arrow", "plus") for seg in segments for k, _ in seg
    )

    if has_vertical_flow:
        max_panels_in_row = max(
            (sum(1 for k, _ in seg if k == "panel") for seg in segments),
            default=1,
        )
        max_cols_in_block = max(
            (
                len((p["cols"] if p["cols"] else p["rows"][0][1]))  # type: ignore[index]
                for seg in segments
                for k, p in seg
                if k == "panel" and p["rows"]  # type: ignore[index]
            ),
            default=4,
        )
        is_4wide = max_panels_in_row >= 4
        cell_w = 13.5 if is_4wide else 15.5
        cell_h = 13.5 if is_4wide else 14.5
        lbl_w = 15.0 if is_4wide else 16.5
        gutter = 2.6
        bridge_thick = 3.0 if is_4wide else 3.2
        seam_w = 4.5 if is_4wide else 5.0
        col_hdr_sz = "6.2pt" if is_4wide else "6.4pt"
        row_lbl_sz = "6.3pt" if is_4wide else "6.5pt"
        cell_txt_sz = "6.8pt" if is_4wide else "7.0pt"
        title_sz = "7.5pt" if is_4wide else "7.7pt"
        note_sz = "7.0pt" if is_4wide else "7.2pt"
        panel_pad = "x: 5.5pt, y: 4pt" if is_4wide else "x: 6.5pt, y: 4.5pt"

        if fig_width is None:
            if max_panels_in_row == 1:
                fig_width = "190pt" if max_cols_in_block <= 4 else "240pt"
            elif max_panels_in_row == 2:
                fig_width = "295pt"
            else:
                fig_width = "100%"

        def _pill_placed(
            x_expr: str,
            y_pt: float,
            text_lbl: str,
            *,
            bg: str = "#E2E8F0",
            bd: str = "#CBD5E1",
            fg: str = "#1E293B",
        ) -> str:
            return (
                f'      #place(top + left, dx: {x_expr} - 52pt, dy: {y_pt:.1f}pt)[#box(width: 104pt)[#align(center)['
                f'#box(inset: (x: 5pt, y: 1.6pt), radius: 2pt, fill: rgb("{bg}"), stroke: 0.55pt + rgb("{bd}"))['
                f'#text(size: 7.1pt, weight: "bold", fill: rgb("{fg}"))[{inline(text_lbl)}]]]]]'
            )

        def _conn_vertical(xs: list[float], labels: list[str], *, h: float = 24.0) -> str:
            lines: list[str] = []
            pills: list[str] = []
            for x, lbl in zip(xs, labels):
                lines.append(
                    f'      #place(top + left)[#line(start: ({x} * w, 0pt), end: ({x} * w, {h}pt), stroke: 1.1pt + rgb("#2563EB"))]'
                )
                if lbl:
                    pills.append(_pill_placed(f"{x} * w", (h - 12.0) / 2.0, lbl))
            return (
                "  #layout(size => {\n"
                "    let w = size.width\n"
                f"    block(width: w, height: {h}pt)[\n"
                + "\n".join(lines + pills)
                + "\n    ]\n  })"
            )

        def _conn_split(groups: list[tuple[float, list[tuple[float, str]]]], *, h: float = 32.0, branch_y: float = 7.0) -> str:
            lines: list[str] = []
            dots: list[str] = []
            pills: list[str] = []
            for parent_x, children in groups:
                lines.append(
                    f'      #place(top + left)[#line(start: ({parent_x} * w, 0pt), end: ({parent_x} * w, {branch_y}pt), stroke: 1.1pt + rgb("#2563EB"))]'
                )
                dots.append(
                    f'      #place(top + left, dx: {parent_x} * w - 1.8pt, dy: {branch_y - 1.8:.1f}pt)'
                    '[#circle(radius: 1.8pt, fill: rgb("#2563EB"))]'
                )
                xs = [cx for cx, _ in children]
                lines.append(
                    f'      #place(top + left)[#line(start: ({min(xs)} * w, {branch_y}pt), end: ({max(xs)} * w, {branch_y}pt), stroke: 1.1pt + rgb("#2563EB"))]'
                )
                pill_y = branch_y + (h - branch_y - 12.0) / 2.0
                for cx, lbl in children:
                    lines.append(
                        f'      #place(top + left)[#line(start: ({cx} * w, {branch_y}pt), end: ({cx} * w, {h}pt), stroke: 1.1pt + rgb("#2563EB"))]'
                    )
                    if lbl:
                        pills.append(_pill_placed(f"{cx} * w", pill_y, lbl))
            return (
                "  #layout(size => {\n"
                "    let w = size.width\n"
                f"    block(width: w, height: {h}pt)[\n"
                + "\n".join(lines + dots + pills)
                + "\n    ]\n  })"
            )

        def _conn_merge(left_x: float, right_x: float, out_x: float, label: str, *, h: float = 32.0, join_y: float = 8.0) -> str:
            pill_y = join_y + (h - join_y - 12.0) / 2.0
            return (
                "  #layout(size => {\n"
                "    let w = size.width\n"
                f"    block(width: w, height: {h}pt)[\n"
                f'      #place(top + left)[#line(start: ({left_x} * w, 0pt), end: ({left_x} * w, {join_y}pt), stroke: 1.1pt + rgb("#2563EB"))]\n'
                f'      #place(top + left)[#line(start: ({right_x} * w, 0pt), end: ({right_x} * w, {join_y}pt), stroke: 1.1pt + rgb("#2563EB"))]\n'
                f'      #place(top + left)[#line(start: ({left_x} * w, {join_y}pt), end: ({right_x} * w, {join_y}pt), stroke: 1.1pt + rgb("#2563EB"))]\n'
                f'      #place(top + left, dx: {out_x} * w - 1.8pt, dy: {join_y - 1.8:.1f}pt)[#circle(radius: 1.8pt, fill: rgb("#2563EB"))]\n'
                f'      #place(top + left)[#line(start: ({out_x} * w, {join_y}pt), end: ({out_x} * w, {h}pt), stroke: 1.1pt + rgb("#2563EB"))]\n'
                + (_pill_placed(f"{out_x} * w", pill_y, label) + "\n" if label else "")
                + "    ]\n  })"
            )

        def _conn_xmerge(lbl_left: str, lbl_right: str, *, h: float = 42.0) -> str:
            return (
                "  #layout(size => {\n"
                "    let w = size.width\n"
                f"    block(width: w, height: {h}pt)[\n"
                '      #place(top + left)[#line(start: (0.125 * w, 0pt), end: (0.125 * w, 8pt), stroke: 1.15pt + rgb("#2563EB"))]\n'
                '      #place(top + left)[#line(start: (0.875 * w, 0pt), end: (0.875 * w, 8pt), stroke: 1.15pt + rgb("#2563EB"))]\n'
                '      #place(top + left)[#line(start: (0.125 * w, 8pt), end: (0.875 * w, 8pt), stroke: 1.15pt + rgb("#2563EB"))]\n'
                '      #place(top + left, dx: 0.25 * w - 1.8pt, dy: 6.2pt)[#circle(radius: 1.8pt, fill: rgb("#2563EB"))]\n'
                f'      #place(top + left)[#line(start: (0.25 * w, 8pt), end: (0.25 * w, {h}pt), stroke: 1.15pt + rgb("#2563EB"))]\n'
                '      #place(top + left, dx: 0.375 * w - 3.0pt, dy: 6.0pt)[#rect(width: 6.0pt, height: 4.0pt, fill: rgb("#F8FAFC"))]\n'
                '      #place(top + left, dx: 0.625 * w - 3.0pt, dy: 6.0pt)[#rect(width: 6.0pt, height: 4.0pt, fill: rgb("#F8FAFC"))]\n'
                '      #place(top + left)[#line(start: (0.375 * w, 0pt), end: (0.375 * w, 15pt), stroke: 1.15pt + rgb("#0D9488"))]\n'
                '      #place(top + left)[#line(start: (0.625 * w, 0pt), end: (0.625 * w, 15pt), stroke: 1.15pt + rgb("#0D9488"))]\n'
                '      #place(top + left)[#line(start: (0.375 * w, 15pt), end: (0.75 * w, 15pt), stroke: 1.15pt + rgb("#0D9488"))]\n'
                '      #place(top + left, dx: 0.625 * w - 1.8pt, dy: 13.2pt)[#circle(radius: 1.8pt, fill: rgb("#0D9488"))]\n'
                f'      #place(top + left)[#line(start: (0.75 * w, 15pt), end: (0.75 * w, {h}pt), stroke: 1.15pt + rgb("#0D9488"))]\n'
                + (_pill_placed("0.25 * w", 24.5, lbl_left, bg="#EFF6FF", bd="#93C5FD", fg="#1E3A8A") + "\n" if lbl_left else "")
                + (_pill_placed("0.75 * w", 24.5, lbl_right, bg="#F0FDFA", bd="#5EEAD4", fg="#115E59") + "\n" if lbl_right else "")
                + "    ]\n  })"
            )

        stack_rows: list[str] = []
        for seg_idx, seg_items in enumerate(segments):
            if seg_idx > 0:
                ckind, cpay = row_conns[seg_idx - 1]
                prev_n = sum(1 for k, _ in segments[seg_idx - 1] if k == "panel")
                next_n = sum(1 for k, _ in seg_items if k == "panel")
                if ckind == "down":
                    n_col = max(prev_n, next_n, 1)
                    xs = [(i + 0.5) / n_col for i in range(n_col)]
                    stack_rows.append(_conn_vertical(xs, [str(cpay)] * n_col))
                elif ckind == "down_multi":
                    labels_dm: list[str] = cpay  # type: ignore[assignment]
                    n_col = len(labels_dm)
                    xs = [(i + 0.5) / n_col for i in range(n_col)]
                    stack_rows.append(_conn_vertical(xs, labels_dm))
                elif ckind == "merge":
                    stack_rows.append(_conn_merge(0.25, 0.75, 0.5, str(cpay)))
                elif ckind == "split":
                    slabels_sp: list[str] = cpay  # type: ignore[assignment]
                    if len(slabels_sp) == 4:
                        stack_rows.append(
                            _conn_split(
                                [
                                    (0.25, [(0.125, slabels_sp[0]), (0.375, slabels_sp[1])]),
                                    (0.75, [(0.625, slabels_sp[2]), (0.875, slabels_sp[3])]),
                                ]
                            )
                        )
                    else:
                        n_sp = max(len(slabels_sp), 2)
                        children = [((i + 0.5) / n_sp, slabels_sp[i] if i < len(slabels_sp) else "") for i in range(n_sp)]
                        stack_rows.append(_conn_split([(0.5, children)]))
                elif ckind == "xmerge":
                    xlabels_xm: list[str] = cpay  # type: ignore[assignment]
                    xl1 = xlabels_xm[0] if len(xlabels_xm) > 0 else ""
                    xl2 = xlabels_xm[1] if len(xlabels_xm) > 1 else xl1
                    stack_rows.append(_conn_xmerge(xl1, xl2))

            row_panels = [p for k, p in seg_items if k == "panel"]
            if row_panels:
                rendered_cells: list[str] = []
                for pnl in row_panels:
                    pnl_typst, _ = _render_shapegrid_panel(
                        pnl,  # type: ignore[arg-type]
                        inline=inline,
                        cell_w=cell_w,
                        cell_h=cell_h,
                        seam_w=seam_w,
                        lbl_w=lbl_w,
                        gutter=gutter,
                        bridge_thick=bridge_thick,
                        col_hdr_sz=col_hdr_sz,
                        row_lbl_sz=row_lbl_sz,
                        cell_txt_sz=cell_txt_sz,
                        title_sz=title_sz,
                        note_sz=note_sz,
                        panel_pad=panel_pad,
                        panel_extra_w=13.0,
                        use_block=True,
                        used_keys=used_keys,
                        used_seam_ref=used_seam_ref,
                    )
                    rendered_cells.append(f"[#align(center)[#{pnl_typst}]]")
                cols_fr = ", ".join(["1fr"] * len(row_panels))
                stack_rows.append(
                    f"  #grid(columns: ({cols_fr}), column-gutter: 0pt, row-gutter: 0pt, align: center + top, {', '.join(rendered_cells)})"
                )

        if caption:
            stack_rows.append(
                f'  #v(6pt)\n  #align(center)[#text(size: 8.3pt, weight: "bold", fill: rgb("#334155"))[{inline(caption)}]]'
            )
        if fig_meta_typst:
            stack_rows.insert(0, f"{fig_meta_typst}\n  #v(4pt)")
        return (
            f'#align(center)[#block(breakable: false, width: {fig_width}, inset: (x: 8pt, y: 7pt), '
            'fill: rgb("#F8FAFC"), stroke: 0.6pt + rgb("#CBD5E1"), radius: 4pt, above: 0.8em, below: 0.8em)[\n'
            '  #set text(top-edge: "cap-height", bottom-edge: "baseline")\n'
            "  #set block(spacing: 0pt)\n"
            "  #set par(first-line-indent: 0em, spacing: 0pt)\n"
            + "\n".join(stack_rows)
            + "\n]]"
        )

    # 静态并排对照或横向演变块（向后兼容旧稿）
    body_rows: list[str] = []
    static_single_panel = False
    for seg_items in segments:
        if not seg_items:
            continue
        panel_count = sum(1 for k, _ in seg_items if k == "panel")
        has_conn = any(k in ("arrow", "plus") for k, _ in seg_items)
        if len(segments) == 1 and panel_count == 1 and not has_conn:
            static_single_panel = True
        compact = panel_count >= 3 and has_conn
        dense = panel_count >= 4 and not has_conn
        rendered_tokens: list[tuple[str, float, str]] = []

        for kind, payload in seg_items:
            if kind == "plus":
                plus_typst = (
                    'box(width: 16pt)[#align(center)['
                    '#text(size: 12pt, fill: rgb("#2563EB"), weight: "bold")[+]]]'
                )
                rendered_tokens.append(("plus", 16.0, plus_typst))
                continue
            if kind == "arrow":
                alabel = str(payload)
                char_w = 5.6 if compact else 6.6
                est_w = max(26.0 if compact else 32.0, 10.0 + len(alabel) * char_w)
                label_part = (
                    f'#text(size: {"7.2pt" if compact else "7.8pt"}, fill: rgb("#475569"))[{inline(alabel)}]\n    #v(-0.25em)\n'
                    if alabel
                    else ""
                )
                arrow_typst = (
                    f"box(width: {est_w:.1f}pt)[#align(center)[\n"
                    f"  #set par(first-line-indent: 0em, leading: 0.4em)\n"
                    f"  {label_part}"
                    f'  #text(size: {"10pt" if compact else "11pt"}, fill: rgb("#2563EB"), weight: "bold")[→]\n'
                    f"]]"
                )
                rendered_tokens.append(("arrow", est_w, arrow_typst))
                continue

            panel = payload  # type: ignore[assignment]
            rows_p: list[tuple[str, list[str]]] = panel["rows"]  # type: ignore[index]
            if not rows_p:
                continue
            max_cell_len = max(
                (len(_shapegrid_cell_style(rtok)[4]) for _, rtoks in rows_p for rtok in rtoks if rtok != "|"),
                default=1,
            )
            has_row_label = any(lbl for lbl, _ in rows_p)
            if dense:
                cell_w, cell_h, seam_w = (14.5 if max_cell_len <= 2 else 18.0), 14.0, 4.5
                lbl_w = 15.0 if has_row_label else 0.0
                bridge_thick = 3.0
                col_hdr_sz, row_lbl_sz, cell_txt_sz = "6.3pt", "6.4pt", "6.8pt"
                title_sz, note_sz = "7.6pt", "6.9pt"
                panel_pad, panel_extra_w = "x: 5pt, y: 4pt", 12.0
            elif compact:
                cell_w, cell_h, seam_w = (15.5 if max_cell_len <= 2 else 20.0), 14.5, 5.0
                lbl_w = 16.0 if has_row_label else 0.0
                bridge_thick = 3.2
                col_hdr_sz, row_lbl_sz, cell_txt_sz = "6.6pt", "6.8pt", "7.1pt"
                title_sz, note_sz = "7.9pt", "7.2pt"
                panel_pad, panel_extra_w = "x: 6pt, y: 4.5pt", 15.0
            else:
                cell_w, cell_h, seam_w = (17.5 if max_cell_len <= 2 else 22.0), 16.0, 6.0
                lbl_w = 17.5 if has_row_label else 0.0
                bridge_thick = 3.2
                col_hdr_sz, row_lbl_sz, cell_txt_sz = "6.9pt", "7.1pt", "7.5pt"
                title_sz, note_sz = "8.2pt", "7.5pt"
                panel_pad, panel_extra_w = "x: 6.5pt, y: 4.5pt", 16.0

            panel_typst, est_panel_w = _render_shapegrid_panel(
                panel,
                inline=inline,
                cell_w=cell_w,
                cell_h=cell_h,
                seam_w=seam_w,
                lbl_w=lbl_w,
                gutter=2.6,
                bridge_thick=bridge_thick,
                col_hdr_sz=col_hdr_sz,
                row_lbl_sz=row_lbl_sz,
                cell_txt_sz=cell_txt_sz,
                title_sz=title_sz,
                note_sz=note_sz,
                panel_pad=panel_pad,
                panel_extra_w=panel_extra_w,
                use_block=False,
                used_keys=used_keys,
                used_seam_ref=used_seam_ref,
            )
            rendered_tokens.append(("panel", est_panel_w, panel_typst))

        max_row_w = 428.0
        rows_of_items: list[list[tuple[str, str]]] = []
        curr_row: list[tuple[str, str]] = []
        curr_w = 0.0
        for tk_kind, tk_w, tk_typst in rendered_tokens:
            gap = 5.0 if curr_row else 0.0
            if curr_row and tk_kind == "panel" and curr_w + gap + tk_w > max_row_w:
                carried: list[tuple[str, str]] = []
                if curr_row and curr_row[-1][0] in ("arrow", "plus"):
                    carried.append(curr_row.pop())
                if curr_row:
                    rows_of_items.append(curr_row)
                curr_row = carried + [(tk_kind, tk_typst)]
                curr_w = tk_w + (24.0 if carried else 0.0)
            else:
                curr_row.append((tk_kind, tk_typst))
                curr_w += gap + tk_w
        if curr_row:
            rows_of_items.append(curr_row)

        eq_gutter = "5pt" if dense else "8pt"
        for r in rows_of_items:
            if not has_conn and len(r) >= 2:
                cols_fr = ", ".join(["1fr"] * len(r))
                cells = ", ".join(f"[#align(center)[#{item}]]" for _, item in r)
                body_rows.append(
                    f"  #grid(columns: ({cols_fr}), align: center + horizon, column-gutter: {eq_gutter}, {cells})"
                )
            else:
                body_rows.append(
                    f'  #align(center)[#grid(columns: ({", ".join(["auto"] * len(r))}), align: horizon, column-gutter: 5pt, {", ".join(f"[#{item}]" for _, item in r)})]'
                )

    legend_parts: list[str] = []
    if show_legend:
        if "normal" in used_keys:
            legend_parts.append("N Normal" if lang == "en" else "N 普通角")
        if "normal_alt" in used_keys:
            legend_parts.append("M Group 2" if lang == "en" else "M 异组角")
        if "crystal" in used_keys:
            legend_parts.append("C Crystal" if lang == "en" else "C 晶体")
        if "shatter" in used_keys:
            legend_parts.append("× Shattered" if lang == "en" else "× 碎晶")
        if "pin" in used_keys:
            legend_parts.append("P Pin" if lang == "en" else "P 顶针")
        if "anchor" in used_keys:
            legend_parts.append("* Anchor" if lang == "en" else "* 目标锚点")
        if "unknown" in used_keys:
            legend_parts.append("? Open" if lang == "en" else "? 待定")
        if "empty" in used_keys:
            legend_parts.append("· Empty" if lang == "en" else "· 空格")
        if used_seam_ref[0]:
            legend_parts.append("┆ Seam" if lang == "en" else "┆ 切缝")

    legend_head = "Legend: " if lang == "en" else "图例："
    legend_typst = (
        f'\n  #v(0.3em)\n  #align(center)[#text(size: 7.6pt, fill: rgb("#64748B"))[{legend_head}{" · ".join(legend_parts)}]]'
        if legend_parts
        else ""
    )
    caption_typst = (
        f'\n  #v(0.3em)\n  #align(center)[#text(size: 8.5pt, weight: "bold", fill: rgb("#334155"))[{inline(caption)}]]'
        if caption
        else ""
    )
    outer_w = fig_width if fig_width is not None else ("295pt" if static_single_panel else "100%")
    return (
        f'#align(center)[#block(breakable: false, width: {outer_w}, inset: (x: 8pt, y: 7pt), fill: rgb("#F8FAFC"), '
        'stroke: 0.6pt + rgb("#CBD5E1"), radius: 4pt, above: 0.85em, below: 0.85em)[\n'
        '  #set text(top-edge: "cap-height", bottom-edge: "baseline")\n'
        '  #set par(first-line-indent: 0em)\n'
        + (f"{fig_meta_typst}\n  #v(4pt)\n" if fig_meta_typst else "")
        + "\n  #v(0.45em)\n".join(body_rows)
        + legend_typst
        + caption_typst
        + "\n]]"
    )


_FLOW_STYLES = {
    "start": ('rgb("#EFF6FF")', '0.9pt + rgb("#2563EB")', 'rgb("#1E3A8A")'),
    "step": ("white", '0.75pt + rgb("#94A3B8")', 'rgb("#0F172A")'),
    "check": ('rgb("#FFFBEB")', '0.85pt + rgb("#D97706")', 'rgb("#92400E")'),
    "ok": ('rgb("#F0FDF4")', '0.85pt + rgb("#16A34A")', 'rgb("#166534")'),
    "fail": ('rgb("#FEF2F2")', '0.85pt + rgb("#DC2626")', 'rgb("#991B1B")'),
}


def _render_flow_box(kind: str, raw_payload: str, inline: Callable[[str], str], *, full_width: bool = False) -> str:
    """渲染单个 ```flow 节点圆角卡片。"""
    fill, stroke, title_fg = _FLOW_STYLES[kind]
    if "|" in raw_payload:
        head, desc = (part.strip() for part in raw_payload.split("|", 1))
    else:
        head, desc = raw_payload.strip(), ""
    desc_part = (
        f'\n  #v(0.2em)\n  #text(size: 8.1pt, fill: rgb("#334155"))[{inline(desc)}]'
        if desc
        else ""
    )
    width_expr = "100%" if full_width else "88%"
    return (
        f'#block(width: {width_expr}, inset: (x: 9pt, y: 6pt), fill: {fill}, stroke: {stroke}, radius: 4pt)[#align(center)[\n'
        f'  #set par(first-line-indent: 0em, leading: 0.52em)\n'
        f'  #text(size: 8.8pt, weight: "bold", fill: {title_fg})[{inline(head)}]{desc_part}\n'
        f']]'
    )


def _render_flow(code_lines: list[str], doc_lang: str) -> str:
    """将 ```flow 块渲染为发现思路与算法分支流程图。"""
    inline = partial(render_inline, lang=doc_lang)
    caption: str | None = None
    body_parts: list[str] = []
    idx = 0
    total = len(code_lines)

    while idx < total:
        raw = code_lines[idx]
        stripped = raw.strip()
        if not stripped:
            idx += 1
            continue
        if stripped.startswith("caption:"):
            caption = stripped.split(":", 1)[1].strip()
            idx += 1
            continue
        if stripped.startswith("down:"):
            lbl = stripped.split(":", 1)[1].strip()
            if lbl:
                body_parts.append(
                    f'  #align(center)[#grid(columns: (auto, auto), align: horizon, column-gutter: 5pt, '
                    f'[#text(size: 11.5pt, weight: "bold", fill: rgb("#2563EB"))[↓]], '
                    f'[#box(inset: (x: 5pt, y: 1.5pt), radius: 2pt, fill: rgb("#E2E8F0"))[#text(size: 7.6pt, fill: rgb("#334155"))[{inline(lbl)}]]])]'
                )
            else:
                body_parts.append('  #align(center)[#text(size: 11.5pt, weight: "bold", fill: rgb("#2563EB"))[↓]]')
            idx += 1
            continue
        if stripped == "branch:":
            idx += 1
            branches: list[tuple[str, str]] = []
            while idx < total:
                bline = code_lines[idx]
                bstripped = bline.strip()
                if not bstripped:
                    idx += 1
                    continue
                if bstripped == "endbranch":
                    idx += 1
                    break
                if not bline.startswith((" ", "\t")) or ":" not in bstripped:
                    break
                bkind, bpay = (p.strip() for p in bstripped.split(":", 1))
                if bkind not in _FLOW_STYLES:
                    break
                branches.append((bkind, bpay))
                idx += 1
            if branches:
                cols = ", ".join(["1fr"] * len(branches))
                cells = ", ".join(
                    f"[{_render_flow_box(bk, bp, inline, full_width=True)}]"
                    for bk, bp in branches
                )
                body_parts.append(
                    f'  #grid(columns: ({cols}), column-gutter: 7pt, align: top, {cells})'
                )
            continue
        if ":" in stripped:
            nkind, npay = (p.strip() for p in stripped.split(":", 1))
            if nkind in _FLOW_STYLES:
                body_parts.append(
                    f'  #align(center)[{_render_flow_box(nkind, npay, inline, full_width=False)}]'
                )
        idx += 1

    if not body_parts:
        return ""
    caption_typst = (
        f'\n  #v(0.35em)\n  #align(center)[#text(size: 8.6pt, weight: "bold", fill: rgb("#334155"))[{inline(caption)}]]'
        if caption
        else ""
    )
    return (
        '#block(breakable: false, width: 100%, inset: (x: 10pt, y: 8pt), fill: rgb("#F8FAFC"), '
        'stroke: 0.6pt + rgb("#CBD5E1"), radius: 4pt, above: 0.9em, below: 0.9em)[\n'
        '  #set text(top-edge: "cap-height", bottom-edge: "baseline")\n'
        '  #set par(first-line-indent: 0em)\n'
        + "\n  #v(0.35em)\n".join(body_parts)
        + caption_typst
        + "\n]"
    )


def _render_code_block(code_lines: list[str], lang: str, doc_lang: str = "zh") -> str:
    """将 Python 片段渲染为语法高亮卡片，或将普通代码块渲染为等宽框。"""
    norm_lang = lang.strip().lower()
    if norm_lang == "shapegrid":
        return _render_shapegrid(code_lines, doc_lang)
    if norm_lang == "flow":
        return _render_flow(code_lines, doc_lang)

    header_label: str | None = None
    content_lines = list(code_lines)
    if norm_lang in ("python", "py") and content_lines:
        first = content_lines[0].strip()
        for prefix in ("# 文件：", "# 文件:", "# File:", "# file:"):
            if first.startswith(prefix):
                header_label = first[len(prefix) :].strip()
                content_lines = content_lines[1:]
                break
    elif norm_lang in ("csharp", "cs") and content_lines:
        first = content_lines[0].strip()
        for prefix in ("// 文件：", "// 文件:", "// 源码：", "// 源码:",
                       "// File:", "// file:", "// Source:", "// source:"):
            if first.startswith(prefix):
                header_label = first[len(prefix) :].strip()
                content_lines = content_lines[1:]
                break

    body = "\n".join(content_lines).rstrip()
    escaped = body.replace("\\", "\\\\").replace('"', '\\"')
    if norm_lang in ("python", "py", "csharp", "cs"):
        is_cs = norm_lang in ("csharp", "cs")
        raw_lang = "csharp" if is_cs else "python"
        accent = 'rgb("#0F766E")' if is_cs else 'rgb("#2563EB")'
        header_bg = 'rgb("#E6F4F1")' if is_cs else 'rgb("#E2E8F0")'
        header_fg = 'rgb("#115E59")' if is_cs else 'rgb("#334155")'
        font_size = "8.2pt" if is_cs else "8.4pt"
        leading = "0.58em" if is_cs else "0.60em"
        breakable = "false" if len(content_lines) <= 32 else "true"
        header_typst = ""
        if header_label:
            header_text = (
                f'#text(font: ("Cascadia Mono", "Consolas", "Microsoft YaHei"), '
                f'size: 7.8pt, fill: {header_fg}, weight: "bold")[{escape_typst_text(header_label)}]'
            )
            if not is_cs:
                link_match = re.match(
                    r"^(shapez2_tmam/[^\s:]+?\.py)\b(?:.*?\(L(\d+)[–-]L?(\d+)\))?",
                    header_label,
                )
                if link_match:
                    py_path, start_line, end_line = link_match.groups()
                    code_url = f"{REPO_BLOB_BASE}/{py_path}" + (
                        f"#L{start_line}-L{end_line}" if start_line else ""
                    )
                    escaped_code_url = code_url.replace("\\", "\\\\").replace('"', '\\"')
                    header_text = (
                        f'#link("{escaped_code_url}")[#text(font: ("Cascadia Mono", "Consolas", "Microsoft YaHei"), '
                        f'size: 7.8pt, fill: rgb("#1E40AF"), weight: "bold")[{escape_typst_text(header_label)} ↗]]'
                    )
            header_typst = (
                f'  #block(width: 100%, fill: {header_bg}, inset: (x: 8pt, y: 3.5pt), radius: (top-right: 3pt))[\n'
                f'    #set par(first-line-indent: 0em)\n'
                f'    {header_text}\n'
                f'  ]\n'
            )
        return (
            f'#block(breakable: {breakable}, width: 100%, clip: true, radius: 3pt, '
            f'stroke: (left: 2.5pt + {accent}, top: 0.45pt + rgb("#CBD5E1"), right: 0.45pt + rgb("#CBD5E1"), bottom: 0.45pt + rgb("#CBD5E1")), '
            f'fill: rgb("#F8FAFC"), above: 0.85em, below: 0.9em)[\n'
            f'{header_typst}'
            f'  #pad(x: 9pt, y: 6.5pt)[\n'
            f'    #set par(first-line-indent: 0em, leading: {leading})\n'
            f'    #set text(size: {font_size})\n'
            f'    #raw(lang: "{raw_lang}", block: true, "{escaped}")\n'
            f'  ]\n'
            f']'
        )

    breakable = "false" if len(content_lines) <= 22 else "true"
    lang_arg = f'lang: "{norm_lang}", ' if norm_lang else ""
    return (
        f"#block(breakable: {breakable}, width: 100%, inset: (x: 10pt, y: 7pt), "
        f"stroke: (left: 1.4pt + luma(150), top: 0.35pt + luma(210), bottom: 0.35pt + luma(210), right: 0.35pt + luma(210)), "
        f"fill: luma(250), above: 0.85em, below: 0.85em)[\n"
        f"  #set par(first-line-indent: 0em, leading: 0.58em)\n"
        f'  #raw({lang_arg}block: true, "{escaped}")\n'
        f"]"
    )


def markdown_to_typst(source_text: str, series_label: str, *, lang: str = "zh") -> str:
    """解析整篇理论 Markdown，输出完整可编译的 Typst 学术论文源码。"""
    lines = source_text.replace("\r\n", "\n").splitlines()
    english = lang == "en"
    title = "Shapez 2 TMAM Theory" if english else "Shapez 2 TMAM 理论论文"
    inline = partial(render_inline, lang=lang)
    thm_plain = EN_THM_PLAIN_RE if english else THM_PLAIN_RE
    thm_def = EN_THM_DEF_RE if english else THM_DEF_RE
    proof_start = EN_PROOF_START_RE if english else PROOF_START_RE
    abs_re = re.compile(r"^\*\*Abstract\.\*\*\s*(.*)$" if english else r"^\*\*摘要[。：:]?\*\*\s*(.*)$")
    kw_re = re.compile(r"^\*\*Keywords:\*\*\s*(.*)$" if english else r"^\*\*关键词[。：:]?\*\*\s*(.*)$")
    qed_re = EN_QED_RE if english else ZH_QED_RE
    abstract_body: str | None = None
    keywords_body: str | None = None

    blocks: list[tuple[str, object]] = []
    idx = 0
    n = len(lines)
    first_h1 = True

    while idx < n:
        line = lines[idx]
        stripped = line.strip()
        if not stripped:
            idx += 1
            continue

        # 顶层标题
        if first_h1 and stripped.startswith("# "):
            title = stripped[2:].strip()
            first_h1 = False
            idx += 1
            continue

        # 跳过旧式“理论论文正文”或“章节说明”套话
        if stripped in ("**理论论文正文**", "理论论文正文"):
            idx += 1
            continue
        if stripped == "## 章节说明":
            idx += 1
            while idx < n and not lines[idx].startswith("## "):
                idx += 1
            continue

        # 旧式“## 文献章节 k：xxx.md”转为温和的来源题注，不再充当重复一级大标题
        lit_match = re.match(r"^##\s+文献章节\s*\d+[：:]\s*(.+)$", stripped)
        if lit_match:
            idx += 1
            continue

        # 数学行间公式块 $$ ... $$
        if stripped.startswith("$$"):
            if stripped.endswith("$$") and len(stripped) > 4:
                blocks.append(("math", stripped[2:-2].strip()))
                idx += 1
                continue
            idx += 1
            math_lines = []
            while idx < n and not lines[idx].strip().startswith("$$"):
                math_lines.append(lines[idx])
                idx += 1
            if idx < n:
                idx += 1
            blocks.append(("math", "\n".join(math_lines)))
            continue

        # 围栏代码块 ```...```
        if stripped.startswith("```"):
            code_lang = stripped[3:].strip()
            idx += 1
            code_lines = []
            while idx < n and not lines[idx].strip().startswith("```"):
                code_lines.append(lines[idx])
                idx += 1
            if idx < n:
                idx += 1
            blocks.append(("code", (code_lines, code_lang)))
            continue

        # 各级章节标题
        h_match = re.match(r"^(#{2,5})\s+(.+?)\s*#*$", stripped)
        if h_match:
            hashes, raw_h = h_match.groups()
            level = len(hashes) - 1  # ## -> 1, ### -> 2, #### -> 3
            heading_text = _strip_heading_number(raw_h)
            unnumbered = EN_REFERENCES_RE.match(heading_text) if english else heading_text == "文献来源与参考卷索引"
            if level == 1 and unnumbered:
                blocks.append(("unnumbered_h1", heading_text))
            else:
                blocks.append(("heading", (min(level, 3), heading_text)))
            idx += 1
            continue

        # 水平分隔线
        if re.fullmatch(r"---+", stripped):
            idx += 1
            continue

        # 表格
        if stripped.startswith("|"):
            tbl_rows: list[list[str]] = []
            while idx < n and lines[idx].strip().startswith("|"):
                cells = _split_table_row(lines[idx])
                if not all(re.fullmatch(r":?-{2,}:?", c) for c in cells):
                    tbl_rows.append(cells)
                idx += 1
            blocks.append(("table", tbl_rows))
            continue

        # 引用块 > ...
        if stripped.startswith(">"):
            q_lines = []
            while idx < n and lines[idx].strip().startswith(">"):
                q_line = re.sub(r"^>\s?", "", lines[idx].strip())
                q_lines.append(q_line)
                idx += 1
            blocks.append(("quote", " ".join(q_lines)))
            continue

        # 有序或无序列表
        list_m = re.match(r"^(\s*)(?:([-*])|(\d+)\.)\s+(.+)$", line)
        if list_m:
            number = list_m.group(3)
            start = int(number) if number is not None else None
            items: list[str] = []
            while idx < n:
                m = re.match(r"^(\s*)(?:([-*])|(\d+)\.)\s+(.+)$", lines[idx])
                if not m or (m.group(3) is None) != (start is None):
                    break
                item_parts = [m.group(4).strip()]
                idx += 1
                while idx < n and lines[idx].startswith("  ") and not re.match(r"^\s*(?:[-*]|\d+\.)\s+", lines[idx]):
                    if not lines[idx].strip():
                        break
                    item_parts.append(lines[idx].strip())
                    idx += 1
                items.append(" ".join(item_parts))
            blocks.append(("list", (start, items)))
            continue

        # 普通段落（合并连续文本行）
        para_lines = [stripped]
        idx += 1
        while idx < n and lines[idx].strip():
            cand = lines[idx].strip()
            if (
                cand.startswith(("#", "|", "```", "$$", ">", "---"))
                or re.match(r"^(?:[-*]|\d+\.)\s+", cand)
                or any(pattern.match(cand) for pattern in (abs_re, kw_re, thm_plain, thm_def, proof_start))
            ):
                break
            para_lines.append(cand)
            idx += 1
        para = " ".join(para_lines)

        # 提取顶层摘要与关键词
        abs_m = abs_re.match(para)
        if abs_m and abstract_body is None and not blocks:
            abstract_body = abs_m.group(1).strip()
            continue
        kw_m = kw_re.match(para)
        if kw_m and keywords_body is None and len(blocks) <= 1:
            keywords_body = kw_m.group(1).strip()
            continue

        blocks.append(("para", para))

    # 二次扫描：将 **定理/引理/定义...** 与多段 **证明。** ... 证毕。 结构化封装
    body_out: list[str] = []
    b_idx = 0
    total_b = len(blocks)

    while b_idx < total_b:
        btype, bval = blocks[b_idx]
        if btype == "heading":
            lvl, htext = bval  # type: ignore[misc]
            eqs = "=" * int(lvl)
            body_out.append(f"{eqs} {inline(htext)}\n")
            b_idx += 1
            continue
        if btype == "unnumbered_h1":
            body_out.append(f"#heading(level: 1, numbering: none)[{inline(str(bval))}]\n")
            b_idx += 1
            continue
        if btype == "math":
            body_out.append(latex_to_typst_math(str(bval), display=True) + "\n")
            b_idx += 1
            continue
        if btype == "code":
            c_lines, c_lang = bval  # type: ignore[misc]
            body_out.append(_render_code_block(c_lines, c_lang, lang) + "\n")
            b_idx += 1
            continue
        if btype == "table":
            body_out.append(_render_table(bval, lang) + "\n")  # type: ignore[arg-type]
            b_idx += 1
            continue
        if btype == "quote":
            body_out.append(f"#quote-env[{inline(str(bval))}]\n")
            b_idx += 1
            continue
        if btype == "list":
            start, items = bval  # type: ignore[misc]
            list_lines = ["#block(above: 0.65em, below: 0.65em)["]
            for index, item in enumerate(items):
                marker = "-" if start is None else f"{start + index}."
                list_lines.append(f"  {marker} {inline(item)}")
            list_lines.append("]\n")
            body_out.append("\n".join(list_lines))
            b_idx += 1
            continue

        # 段落：检查是否为定理类、定义类或证明起点
        para_str = str(bval)
        m_plain = thm_plain.match(para_str)
        if m_plain:
            kind, suffix, rest = m_plain.groups()
            head = f"{kind} {suffix.strip()}".strip()
            body_out.append(f"#thm-plain[{inline(head)}][{inline(rest)}]\n")
            b_idx += 1
            continue

        m_def = thm_def.match(para_str)
        if m_def:
            kind, suffix, rest = m_def.groups()
            head = f"{kind} {suffix.strip()}".strip()
            body_out.append(f"#thm-def[{inline(head)}][{inline(rest)}]\n")
            b_idx += 1
            continue

        m_proof = proof_start.match(para_str)
        if m_proof:
            p_kind, p_note, p_rest = m_proof.groups()
            p_head = f"{p_kind}{p_note}".strip()
            # 收集证明体直到遇到“证毕。”、“□”或下一个章节/定理/证明
            proof_parts: list[str] = []

            def _strip_qed(text: str) -> tuple[str, bool]:
                cleaned, count = qed_re.subn("", text.rstrip())
                if not english and not count:
                    cleaned, count = re.subn(r"(?:引理|命题|定理)得证。$", "", text.rstrip())
                return cleaned, bool(count)

            first_clean, ended = _strip_qed(p_rest)
            proof_parts.append(inline(first_clean))
            ended_in_list = False
            b_idx += 1

            while not ended and b_idx < total_b:
                nt, nv = blocks[b_idx]
                if nt in ("heading", "unnumbered_h1"):
                    break
                if nt == "para":
                    ns = str(nv)
                    if thm_plain.match(ns) or thm_def.match(ns) or proof_start.match(ns):
                        break
                    nclean, ended = _strip_qed(ns)
                    if nclean:
                        proof_parts.append("\n\n" + inline(nclean))
                    ended_in_list = False
                    b_idx += 1
                elif nt == "math":
                    proof_parts.append("\n" + latex_to_typst_math(str(nv), display=True) + "\n")
                    ended_in_list = False
                    b_idx += 1
                elif nt == "table":
                    proof_parts.append("\n" + _render_table(nv, lang) + "\n")  # type: ignore[arg-type]
                    ended_in_list = False
                    b_idx += 1
                elif nt == "list":
                    start, l_items = nv  # type: ignore[misc]
                    ll = ["\n#block(above: 0.45em, below: 0.45em)["]
                    for idx_i, it in enumerate(l_items):
                        mk = "-" if start is None else f"{start + idx_i}."
                        if idx_i == len(l_items) - 1:
                            it_clean, ended = _strip_qed(it)
                            if ended:
                                ll.append(f"  {mk} {inline(it_clean)}#h(1fr)$square.stroked$")
                                ended_in_list = True
                            else:
                                ll.append(f"  {mk} {inline(it_clean)}")
                        else:
                            ll.append(f"  {mk} {inline(it)}")
                    ll.append("]\n")
                    proof_parts.append("\n".join(ll))
                    b_idx += 1
                elif nt == "code":
                    cl, clang = nv  # type: ignore[misc]
                    proof_parts.append("\n" + _render_code_block(cl, clang, lang) + "\n")
                    ended_in_list = False
                    b_idx += 1
                else:
                    break

            joined_proof = "".join(proof_parts).strip()
            qed_tail = "" if ended_in_list else "#h(1fr)$square.stroked$"
            body_out.append(f"#proof-env[{inline(p_head)}][{joined_proof}{qed_tail}]\n")
            continue

        # 跨小节长证明末尾收束句：保留收束语并在行末右对齐补齐证毕墓碑符 □
        stripped_para = para_str.rstrip()
        if qed_re.search(stripped_para):
            trimmed = qed_re.sub("", stripped_para)
            body_out.append(f"{inline(trimmed)}#h(1fr)$square.stroked$\n")
            b_idx += 1
            continue
        if not english and re.search(r"(?:定理|引理|命题|推论)\s*[\d.]*\s*得证。$", stripped_para):
            body_out.append(f"{inline(stripped_para)}#h(1fr)$square.stroked$\n")
            b_idx += 1
            continue

        body_out.append(inline(para_str) + "\n")
        b_idx += 1

    escaped_title = inline(title)
    escaped_series = escape_typst_text(series_label)
    body_font = '("Segoe UI", "Microsoft YaHei", "SimSun")'
    bold_font = '("Segoe UI", "Microsoft YaHei", "SimHei")'
    accent_font = '("Segoe UI", "Microsoft YaHei", "SimSun")'
    proof_font = '("Segoe UI", "Microsoft YaHei", "SimHei")'
    math_font = '("New Computer Modern Math", "Segoe UI", "Microsoft YaHei", "SimSun")'
    raw_font = '("Cascadia Mono", "Consolas", "Microsoft YaHei", "SimSun")'
    region = "us" if english else "cn"
    cjk_spacing = "  cjk-latin-spacing: none,\n" if english else ""
    indent = "1.5em" if english else "2em"
    indent_all = "false" if english else "true"
    theorem_style = ', style: "italic"' if english else ""
    title_hyphenation = ", hyphenate: false" if english else ""
    title_paragraph = ', justify: false, linebreaks: "optimized"' if english else ""
    table_paragraphs = "  set par(justify: false, first-line-indent: 0em, leading: 0.48em)\n"
    author = "ShapezToolkit Theory Research Group" if english else "ShapezToolkit 理论研究组"
    abstract_label = "*Abstract.* " if english else "*摘要：*"
    keywords_label = "*Keywords:* " if english else "*关键词：*"

    abstract_typst = ""
    if abstract_body:
        kw_line = ""
        if keywords_body:
            kw_line = f"\n  #v(0.45em)\n  #noindent[{keywords_label}{inline(keywords_body)}]"
        abstract_typst = f"""
#v(0.8em)
#pad(x: 1.6em)[
  #set text(size: 9.5pt)
  #set par(leading: 0.54em, spacing: 0.90em, first-line-indent: 0em, justify: false)
  {abstract_label}{inline(abstract_body)}{kw_line}
]
"""

    toc_label = "Contents" if english else "目录"
    toc_block = f"""
#block(
  breakable: true,
  width: 100%,
  inset: (x: 15pt, y: 11pt),
  radius: 3pt,
  fill: luma(250),
  stroke: 0.45pt + luma(200),
  above: 0.9em,
  below: 1.2em,
)[
  #set par(first-line-indent: 0em, leading: 0.50em, spacing: 0.35em)
  #text(font: {bold_font}, size: 10.5pt, weight: "bold")[{toc_label}]
  #v(0.45em)
  #show outline.entry.where(level: 1): it => block(above: 0.75em, below: 0.25em)[
    #set text(font: {bold_font}, size: 9.8pt, weight: "bold")
    #it
  ]
  #show outline.entry.where(level: 2): it => block(above: 0.30em, below: 0.15em)[
    #set text(size: 9.2pt, fill: luma(45))
    #it
  ]
  #outline(title: none, depth: 2, indent: 1.5em)
]
"""

    preamble = f"""// 自动由 build_paper_pdf.py 生成的 Typst 学术论文稿
#set document(title: {json.dumps(title, ensure_ascii=False)})
#set page(
  paper: "a4",
  margin: (top: 25mm, bottom: 25mm, left: 25mm, right: 25mm),
  header: context {{
    if counter(page).get().first() > 1 [
      #set text(font: {accent_font}, size: 8.8pt, fill: luma(80))
      #grid(
        columns: (1fr, auto),
        column-gutter: 0.9em,
        align: (left, right),
        [{escaped_title}],
        [{escaped_series}],
      )
      #v(-0.55em)
      #line(length: 100%, stroke: 0.4pt + luma(140))
    ]
  }},
  footer: context [
    #set text(font: ("Segoe UI", "Microsoft YaHei"), size: 9.2pt)
    #align(center)[#counter(page).display("1")]
  ],
)

#set text(
  font: {body_font},
  lang: "{lang}",
  region: "{region}",
{cjk_spacing}  size: 10pt,
  top-edge: 0.88em,
  bottom-edge: -0.24em,
  fill: rgb("#111827"),
)

#set par(
  justify: false,
  leading: 0.58em,
  spacing: 1.05em,
  first-line-indent: (amount: {indent}, all: {indent_all}),
)

#set list(spacing: 0.72em, body-indent: 0.55em)
#set enum(spacing: 0.72em, body-indent: 0.55em)

#set heading(numbering: (..nums) => {{
  let n = nums.pos()
  if n.len() == 1 {{
    numbering("1.", ..n)
  }} else if n.len() <= 3 {{
    numbering("1.1", ..n)
  }}
}})

#show heading: it => {{
  set par(first-line-indent: 0em)
  set text(font: {bold_font}, weight: "bold")
  if it.level == 1 {{
    block(sticky: true, above: 1.55em, below: 0.75em)[#text(size: 14pt)[#it]]
  }} else if it.level == 2 {{
    block(sticky: true, above: 1.25em, below: 0.55em)[#text(size: 11.5pt)[#it]]
  }} else {{
    block(sticky: true, above: 1.0em, below: 0.45em)[#text(size: 10.5pt)[#it]]
  }}
}}

#show strong: set text(font: {bold_font}, weight: "bold")
#show math.equation: set text(font: {math_font}, size: 10pt)
#show math.equation.where(block: true): set block(above: 0.9em, below: 0.9em)
#show raw.where(block: false): it => box(
  fill: rgb("#F1F5F9"),
  inset: (x: 2.8pt, y: 0pt),
  outset: (y: 1.6pt),
  radius: 2.5pt,
)[#text(font: {raw_font}, size: 8.8pt)[#it]]
#show raw.where(block: true): set text(font: {raw_font}, size: 8.6pt, top-edge: "cap-height", bottom-edge: "baseline")
#show figure.where(kind: table): set block(above: 1.0em, below: 1.0em, breakable: true)

#let table-fig(brk, body) = {{
  show figure.where(kind: table): set block(breakable: brk)
{table_paragraphs}  body
}}

#let noindent(body) = {{
  set par(first-line-indent: 0em)
  body
}}

#let thm-plain(head, body) = block(breakable: true, width: 100%, above: 0.9em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  #strong[#head.]#h(0.45em)#text(font: {accent_font}{theorem_style})[#body]
]

#let thm-def(head, body) = block(breakable: true, width: 100%, above: 0.9em, below: 0.9em)[
  #set par(first-line-indent: 0em)
  #strong[#head.]#h(0.45em)#body
]

#let proof-env(head, body) = block(
  breakable: true,
  width: 100%,
  inset: (left: 0.9em, y: 0.2em),
  stroke: (left: 1.2pt + luma(200)),
  above: 0.75em,
  below: 0.95em,
)[
  #set par(first-line-indent: (amount: {indent}, all: false), leading: 0.54em, spacing: 0.95em)
  #set text(size: 9.4pt, fill: luma(50))
  #text(font: {proof_font}, weight: "bold", fill: luma(25))[#head.]#h(0.45em)#body
]

#let quote-env(body) = block(
  breakable: true,
  width: 100%,
  inset: (x: 11pt, y: 7.5pt),
  radius: 3pt,
  fill: rgb("#EFF6FF"),
  stroke: (left: 2.6pt + rgb("#2563EB"), top: 0.35pt + rgb("#BFDBFE"), right: 0.35pt + rgb("#BFDBFE"), bottom: 0.35pt + rgb("#BFDBFE")),
  above: 0.85em,
  below: 0.85em,
)[
  #set par(first-line-indent: 0em, leading: 0.54em)
  #set text(font: {body_font}, size: 9.6pt, fill: rgb("#1E293B"))
  #body
]

// 首页学术论文版头
#align(center)[
  #set par(first-line-indent: 0em, leading: 0.65em{title_paragraph})
  #text(font: {body_font}, size: 9.5pt, fill: luma(70))[{escaped_series}]
  #v(0.55em)
  #text(font: {bold_font}, size: 17.5pt, weight: "bold"{title_hyphenation})[{escaped_title}]
  #v(0.5em)
  #text(font: {accent_font}, size: 10.5pt)[{author}]
]
{abstract_typst}
#v(0.6em)
#line(length: 100%, stroke: 0.5pt + luma(120))
{toc_block}
#v(0.2em)
"""
    return preamble + "\n" + "\n".join(body_out)


def build(source: Path, output: Path, series_label: str, *, lang: str = "zh") -> None:
    """编译单篇论文。排版有警告时保留上次生成的 PDF。"""
    typst_source = markdown_to_typst(source.read_text(encoding="utf-8"), series_label, lang=lang)
    pdf_bytes, warnings = typst.compile_with_warnings(typst_source.encode("utf-8"))
    if warnings:
        raise ValueError("\n".join(map(str, warnings)))
    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_bytes(pdf_bytes)
    print(f"已编译 {output}（{len(pdf_bytes) // 1024} KB，零警告）")


def main(argv: list[str] | None = None) -> int:
    """编译指定语言的整组论文，或从源文件选取单篇。"""
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, help="理论 Markdown 源文件路径")
    parser.add_argument("--output", type=Path, help="导出 PDF 路径")
    parser.add_argument("--all", action="store_true", help="重新排版所选语言的全部论文")
    parser.add_argument("--lang", choices=("zh", "en", "all"), default="all", help="论文语言（默认 all）")
    args = parser.parse_args(argv)
    if args.all and (args.source is not None or args.output is not None):
        parser.error("--source 和 --output 只适用于单篇编译")

    jobs: list[tuple[str, Path, Path, str]] = []
    if args.all:
        for lang, papers in PAPERS.items():
            if args.lang in (lang, "all"):
                jobs.extend((lang, THEORY_DIR / lang / name, ROOT / lang / pdf, label)
                            for name, (pdf, label) in papers.items())
    else:
        source = args.source
        lang = args.lang
        if lang == "all":
            lang = next((part for part in reversed(source.parent.parts) if part in PAPERS), "zh") if source else "zh"
        if source is None:
            source = THEORY_DIR / lang / next(iter(PAPERS[lang]))
        fallback_label = "Shapez 2 TMAM Formal Theory Series" if lang == "en" else "Shapez 2 TMAM 形式化理论论文"
        pdf, label = PAPERS[lang].get(source.name, (source.with_suffix(".pdf").name, fallback_label))
        jobs.append((lang, source, args.output or ROOT / lang / pdf, label))

    failed = False
    for lang, source, output, label in jobs:
        if not source.is_file():
            print(f"缺少 {lang} 论文源码 {source}", file=sys.stderr)
            failed = True
            continue
        try:
            build(source, output, label, lang=lang)
        except (OSError, ValueError, typst.TypstError) as exc:
            print(f"编译失败 {source}\n{exc}", file=sys.stderr)
            failed = True
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
