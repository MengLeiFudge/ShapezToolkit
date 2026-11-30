"""将二代 TMAM 理论 Markdown 编译为学术论文式 A4 PDF（基于 Typst 排版引擎）。"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections.abc import Callable
from functools import partial
from pathlib import Path

import typst

ROOT = Path(__file__).resolve().parent
THEORY_DIR = ROOT.parent / "theory"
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
    ("06-cascades-and-forced-words", "VI", "六", "Cascades-and-Forced-Words"),
    ("07-alternating-reductions", "VII", "七", "Alternating-Reductions-and-Windows"),
    ("08-landing-and-capacity-bounds", "VIII", "八", "Landing-Records-and-Capacity-Bounds"),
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


def _replace_frac(expr: str) -> str:
    """将 \\frac{a}{b} 递归替换为 (a) / (b)。"""
    out: list[str] = []
    i = 0
    needle = r"\frac"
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
        num, k2 = first
        while k2 < len(expr) and expr[k2].isspace():
            k2 += 1
        second = _extract_braced(expr, k2)
        if second is None:
            out.append(needle)
            i = after
            continue
        den, nxt = second
        num_c = _convert_math_body(num)
        den_c = _convert_math_body(den)
        out.append(f"({num_c}) / ({den_c})")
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

    s = _replace_frac(s)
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
        if ch in ("\\", "#", "*", "_", "`", "$", "<", ">", "@", "[", "]", "~"):
            out.append("\\" + ch)
        else:
            out.append(ch)
    res = "".join(out)
    res = res.replace("//", "\\/\\/").replace("/*", "\\/\\*")
    return res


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
        # 4. Markdown 链接 [label](url) -> 保留可读文字
        if text[i] == "[":
            close_b = text.find("]", i + 1)
            if close_b != -1 and close_b + 1 < n and text[close_b + 1] == "(":
                close_p = text.find(")", close_b + 2)
                if close_p != -1:
                    label = text[i + 1 : close_b]
                    tokens.append(render_inline(label, lang=lang))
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
                elif (prev.endswith("$") or prev.startswith("#raw(")) and tok[0] in cjk_close:
                    out.append("\u2060")
                elif prev[-1] in cjk_open and (tok.startswith("$") or tok.startswith("#raw(")):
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


def _render_table(rows: list[list[str]], lang: str) -> str:
    """将 Markdown 表格渲染为学术三线表（booktabs 风格）。"""
    if not rows:
        return ""
    ncols = max(len(r) for r in rows)
    norm_rows = [r + [""] * (ncols - len(r)) for r in rows]
    max_lens = [max(len(r[c].strip()) for r in norm_rows) for c in range(ncols)]
    # 短列使用 auto，宽文本列使用 1fr 自动折行以防溢出页面
    col_specs = []
    align_specs = []
    for max_len in max_lens:
        if max_len <= 18 or ncols >= 4:
            col_specs.append("auto")
        else:
            col_specs.append("1fr")
        align_specs.append("center" if max_len <= 8 else "left")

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


def _shapegrid_cell_style(token: str) -> tuple[str, str, str, str, bool]:
    """返回 (fill, stroke, text_color, display_label, used_key) 描述单元格颜色样式。"""
    alert = False
    raw = token.strip()
    if raw.endswith("!") and len(raw) > 1:
        alert = True
        raw = raw[:-1]
    elif raw.startswith("!") and len(raw) > 1:
        alert = True
        raw = raw[1:]

    if raw in (".", "--", "_"):
        return ('rgb("#F8FAFC")', '0.45pt + rgb("#CBD5E1")', 'rgb("#94A3B8")', "·", "empty")
    if raw in ("X", "x", "Cx", "cx", "×"):
        return (
            'rgb("#FEE2E2")',
            '(paint: rgb("#DC2626"), thickness: 0.85pt, dash: "dashed")',
            'rgb("#991B1B")',
            "×",
            "shatter",
        )
    if raw in ("?", "??"):
        return (
            'rgb("#F1F5F9")',
            '(paint: rgb("#64748B"), thickness: 0.75pt, dash: "dotted")',
            'rgb("#475569")',
            "?",
            "unknown",
        )
    if raw in ("*", "A"):
        stroke = '1.15pt + rgb("#DC2626")' if alert else '0.85pt + rgb("#DB2777")'
        return ('rgb("#FCE7F3")', stroke, 'rgb("#831843")', raw, "anchor")
    if raw in ("M", "N*", "N'"):
        stroke = '1.15pt + rgb("#DC2626")' if alert else '0.85pt + rgb("#0D9488")'
        return ('rgb("#CCFBF1")', stroke, 'rgb("#115E59")', raw, "normal_alt")
    if raw.startswith("C") or raw.startswith("c"):
        stroke = '1.15pt + rgb("#DC2626")' if alert else '0.85pt + rgb("#D97706")'
        return ('rgb("#FEF3C7")', stroke, 'rgb("#92400E")', raw, "crystal")
    if raw.startswith("P") or raw.startswith("p"):
        stroke = '1.15pt + rgb("#DC2626")' if alert else '0.85pt + rgb("#9333EA")'
        return ('rgb("#F3E8FF")', stroke, 'rgb("#581C87")', raw, "pin")
    stroke = '1.15pt + rgb("#DC2626")' if alert else '0.8pt + rgb("#2563EB")'
    return ('rgb("#DBEAFE")', stroke, 'rgb("#1E3A8A")', raw, "normal")


_BADGE_STYLES = {
    "ok": ('rgb("#DCFCE7")', '0.65pt + rgb("#16A34A")', 'rgb("#166534")'),
    "fail": ('rgb("#FEE2E2")', '0.65pt + rgb("#DC2626")', 'rgb("#991B1B")'),
    "warn": ('rgb("#FEF3C7")', '0.65pt + rgb("#D97706")', 'rgb("#92400E")'),
    "info": ('rgb("#DBEAFE")', '0.65pt + rgb("#2563EB")', 'rgb("#1E40AF")'),
}


def _parse_shapegrid_panel(panel_lines: list[str]) -> dict[str, object]:
    """解析单个 shapegrid 面板定义（title/badge/cols/rows/note）。"""
    title: str | None = None
    badge: tuple[str, str] | None = None
    note: str | None = None
    cols_spec: list[str] | None = None
    rows: list[tuple[str, list[str]]] = []
    for raw_line in panel_lines:
        stripped = raw_line.strip()
        if not stripped:
            continue
        if stripped.startswith("title:"):
            title = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("badge:"):
            bval = stripped.split(":", 1)[1].strip()
            parts = bval.split(None, 1)
            bkind = parts[0].lower() if parts and parts[0].lower() in _BADGE_STYLES else "info"
            blabel = parts[1] if len(parts) == 2 else bval
            badge = (bkind, blabel)
        elif stripped.startswith("note:"):
            note = stripped.split(":", 1)[1].strip()
        elif stripped.startswith("cols:"):
            cval = stripped.split(":", 1)[1].strip()
            cols_spec = [] if cval.lower() == "none" else cval.split()
        elif ":" in stripped:
            label_part, cells_part = stripped.split(":", 1)
            rows.append((label_part.strip(), cells_part.split()))
        else:
            rows.append(("", stripped.split()))
    return {"title": title, "badge": badge, "note": note, "cols": cols_spec, "rows": rows}


def _render_shapegrid(code_lines: list[str], lang: str) -> str:
    """将 ```shapegrid 块渲染为彩色向量格网与多步流程图。"""
    caption: str | None = None
    show_legend = True
    items: list[tuple[str, object]] = []
    buf: list[str] = []

    def _flush_panel() -> None:
        nonlocal buf
        if any(line.strip() for line in buf):
            items.append(("panel", _parse_shapegrid_panel(buf)))
        buf = []

    for raw_line in code_lines:
        stripped = raw_line.strip()
        if not buf and stripped.startswith("caption:"):
            caption = stripped.split(":", 1)[1].strip()
            continue
        if not buf and stripped.startswith("legend:"):
            show_legend = stripped.split(":", 1)[1].strip().lower() not in ("off", "false", "no", "none")
            continue
        if stripped == "---":
            _flush_panel()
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
    used_seam = False
    rendered_tokens: list[tuple[str, float, str]] = []

    for kind, payload in items:
        if kind == "arrow":
            alabel = str(payload)
            est_w = max(34.0, 14.0 + len(alabel) * 7.2)
            label_part = f"#text(size: 7.8pt, fill: rgb(\"#475569\"))[{inline(alabel)}]\n    #v(-0.25em)\n" if alabel else ""
            arrow_typst = (
                f"box(width: {est_w:.1f}pt)[#align(center)[\n"
                f"  #set par(first-line-indent: 0em, leading: 0.4em)\n"
                f"  {label_part}"
                f"  #text(size: 11pt, fill: rgb(\"#2563EB\"), weight: \"bold\")[→]\n"
                f"]]"
            )
            rendered_tokens.append(("arrow", est_w, arrow_typst))
            continue

        panel = payload  # type: ignore[assignment]
        rows: list[tuple[str, list[str]]] = panel["rows"]  # type: ignore[index]
        cols_spec: list[str] | None = panel["cols"]  # type: ignore[index]
        if not rows:
            continue

        # 确定最长列模式（含切缝 |）
        template_tokens = cols_spec if cols_spec else rows[0][1]
        if not template_tokens:
            template_tokens = rows[0][1]
        max_cell_len = max(
            (len(tok.strip("!")) for _, rtoks in rows for tok in rtoks if tok != "|"),
            default=1,
        )
        cell_w = 18.0 if max_cell_len <= 2 else 23.0
        cell_h = 16.5
        seam_w = 6.0
        has_row_label = any(lbl for lbl, _ in rows)
        lbl_w = 17.5 if has_row_label else 0.0

        # 根据行与 cols 计算标准列宽度列表
        col_widths: list[str] = []
        est_grid_w = 0.0
        if has_row_label:
            col_widths.append(f"{lbl_w}pt")
            est_grid_w += lbl_w
        for tok in template_tokens:
            if tok == "|":
                col_widths.append(f"{seam_w}pt")
                est_grid_w += seam_w
                used_seam = True
            else:
                col_widths.append(f"{cell_w}pt")
                est_grid_w += cell_w

        grid_cells: list[str] = []
        # 列头标签
        if cols_spec:
            if has_row_label:
                grid_cells.append("[]")
            for ctok in cols_spec:
                if ctok == "|":
                    grid_cells.append(
                        f'[#box(width: {seam_w}pt, height: 11pt)[#align(center)[#line(angle: 90deg, length: 11pt, stroke: (paint: rgb("#DC2626"), thickness: 0.9pt, dash: "dashed"))]]]'
                    )
                else:
                    grid_cells.append(
                        f'[#align(center + bottom)[#text(size: 7.2pt, fill: rgb("#64748B"))[{escape_typst_text(ctok)}]]]'
                    )

        # 数据行
        for rlabel, rtoks in rows:
            if has_row_label:
                grid_cells.append(
                    f'[#box(height: {cell_h}pt)[#align(right + horizon)[#text(size: 7.4pt, fill: rgb("#64748B"), weight: "bold")[{escape_typst_text(rlabel)}]]]]'
                )
            for idx_tok, rtok in enumerate(rtoks):
                if rtok == "|":
                    used_seam = True
                    grid_cells.append(
                        f'[#box(width: {seam_w}pt, height: {cell_h}pt)[#align(center)[#line(angle: 90deg, length: {cell_h}pt, stroke: (paint: rgb("#DC2626"), thickness: 1pt, dash: "dashed"))]]]'
                    )
                    continue
                fill, stroke, fg, disp, key = _shapegrid_cell_style(rtok)
                used_keys.add(key)
                grid_cells.append(
                    f'[#box(width: {cell_w}pt, height: {cell_h}pt, fill: {fill}, stroke: {stroke}, radius: 2pt)[#align(center + horizon)[#text(size: 7.8pt, fill: {fg}, weight: "bold")[{escape_typst_text(disp)}]]]]'
                )
            # 若该行比模板少格，补空格以免 Typst 错列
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
                f'#text(size: 7pt, weight: "bold", fill: {bfg})[{inline(str(blabel))}]]\n  #v(0.2em)\n'
            )
        title_part = (
            f'  #text(size: 8.4pt, weight: "bold", fill: rgb("#1E293B"))[{inline(str(panel["title"]))}]\n  #v(0.25em)\n'
            if panel["title"]
            else ""
        )
        note_part = (
            f'\n  #v(0.25em)\n  #text(size: 7.8pt, fill: rgb("#475569"))[{inline(str(panel["note"]))}]'
            if panel["note"]
            else ""
        )
        panel_typst = (
            f'box(inset: (x: 6pt, y: 5pt), fill: white, stroke: 0.5pt + rgb("#E2E8F0"), radius: 3pt)[#align(center)[\n'
            f'  #set par(first-line-indent: 0em, leading: 0.45em)\n'
            f'{badge_part}'
            f'{title_part}'
            f'  #grid(columns: ({", ".join(col_widths)}), row-gutter: 1.5pt, column-gutter: 1.5pt,\n'
            f'    {", ".join(grid_cells)}\n'
            f'  ){note_part}\n'
            f']]'
        )
        est_panel_w = est_grid_w + 18.0 + max(len(template_tokens) - 1, 0) * 1.5
        rendered_tokens.append(("panel", est_panel_w, panel_typst))

    # 按 425pt 行宽预算自动换行排列多步面板
    max_row_w = 425.0
    rows_of_items: list[list[str]] = []
    curr_row: list[str] = []
    curr_w = 0.0
    for tk_kind, tk_w, tk_typst in rendered_tokens:
        gap = 6.0 if curr_row else 0.0
        if curr_row and tk_kind == "panel" and curr_w + gap + tk_w > max_row_w:
            rows_of_items.append(curr_row)
            curr_row = [tk_typst]
            curr_w = tk_w
        else:
            curr_row.append(tk_typst)
            curr_w += gap + tk_w
    if curr_row:
        rows_of_items.append(curr_row)

    body_rows = [
        f'  #align(center)[#grid(columns: ({", ".join(["auto"] * len(r))}), align: horizon, column-gutter: 5pt, {", ".join(f"[#{item}]" for item in r)})]'
        for r in rows_of_items
    ]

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
            legend_parts.append("P Pin" if lang == "en" else "P 针")
        if "anchor" in used_keys:
            legend_parts.append("* Anchor" if lang == "en" else "* 目标锚点")
        if "unknown" in used_keys:
            legend_parts.append("? Open" if lang == "en" else "? 待定")
        if "empty" in used_keys:
            legend_parts.append("· Empty" if lang == "en" else "· 空格")
        if used_seam:
            legend_parts.append("┆ Seam" if lang == "en" else "┆ 切缝")

    legend_head = "Legend: " if lang == "en" else "图例："
    legend_typst = (
        f'\n  #v(0.3em)\n  #align(center)[#text(size: 7.8pt, fill: rgb("#64748B"))[{legend_head}{" · ".join(legend_parts)}]]'
        if legend_parts
        else ""
    )
    caption_typst = (
        f'\n  #v(0.25em)\n  #align(center)[#text(size: 8.6pt, weight: "bold", fill: rgb("#334155"))[{inline(caption)}]]'
        if caption
        else ""
    )

    return (
        '#block(breakable: false, width: 100%, inset: (x: 8pt, y: 7pt), fill: rgb("#F8FAFC"), '
        'stroke: 0.6pt + rgb("#CBD5E1"), radius: 4pt, above: 0.9em, below: 0.9em)[\n'
        '  #set par(first-line-indent: 0em)\n'
        + "\n  #v(0.45em)\n".join(body_rows)
        + legend_typst
        + caption_typst
        + "\n]"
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

    body = "\n".join(content_lines).rstrip()
    escaped = body.replace("\\", "\\\\").replace('"', '\\"')
    if norm_lang in ("python", "py"):
        breakable = "false" if len(content_lines) <= 32 else "true"
        header_typst = (
            f'  #block(width: 100%, fill: rgb("#E2E8F0"), inset: (x: 8pt, y: 3.5pt), radius: (top-right: 3pt))[\n'
            f'    #set par(first-line-indent: 0em)\n'
            f'    #text(font: ("Consolas", "DejaVu Sans Mono", "SimSun"), size: 7.8pt, fill: rgb("#334155"), weight: "bold")[{escape_typst_text(header_label)}]\n'
            f'  ]\n'
            if header_label
            else ""
        )
        return (
            f'#block(breakable: {breakable}, width: 100%, clip: true, radius: 3pt, '
            f'stroke: (left: 2.5pt + rgb("#2563EB"), top: 0.45pt + rgb("#CBD5E1"), right: 0.45pt + rgb("#CBD5E1"), bottom: 0.45pt + rgb("#CBD5E1")), '
            f'fill: rgb("#F8FAFC"), above: 0.85em, below: 0.9em)[\n'
            f'{header_typst}'
            f'  #pad(x: 9pt, y: 6.5pt)[\n'
            f'    #set par(first-line-indent: 0em, leading: 0.58em)\n'
            f'    #set text(size: 8.5pt)\n'
            f'    #raw(lang: "python", block: true, "{escaped}")\n'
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
    body_font = '"New Computer Modern"' if english else '("New Computer Modern", "SimSun")'
    bold_font = body_font if english else '("New Computer Modern", "SimHei")'
    accent_font = body_font if english else '("New Computer Modern", "KaiTi", "SimSun")'
    proof_font = body_font if english else '("New Computer Modern", "KaiTi", "SimHei")'
    math_font = '"New Computer Modern Math"' if english else '("New Computer Modern Math", "SimSun")'
    raw_font = '("Consolas", "DejaVu Sans Mono")' if english else '("Consolas", "DejaVu Sans Mono", "NSimSun", "SimSun")'
    region = "us" if english else "cn"
    cjk_spacing = "  cjk-latin-spacing: none,\n" if english else ""
    indent = "1.5em" if english else "2em"
    indent_all = "false" if english else "true"
    theorem_style = ', style: "italic"' if english else ""
    title_hyphenation = ", hyphenate: false" if english else ""
    title_paragraph = ', justify: false, linebreaks: "optimized"' if english else ""
    table_paragraphs = "  set par(justify: false, first-line-indent: 0em)\n" if english else ""
    author = "ShapezToolkit Theory Research Group" if english else "ShapezToolkit 理论研究组"
    abstract_label = "*Abstract.* " if english else "*摘要：*"
    keywords_label = "*Keywords:* " if english else "*关键词：*"

    abstract_typst = ""
    if abstract_body:
        kw_line = ""
        if keywords_body:
            kw_line = f"\n  #v(0.35em)\n  #noindent[{keywords_label}{inline(keywords_body)}]"
        abstract_typst = f"""
#v(0.8em)
#pad(x: 1.8em)[
  #set text(size: 9.5pt)
  #set par(leading: 0.72em, first-line-indent: 0em, justify: true)
  {abstract_label}{inline(abstract_body)}{kw_line}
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
    #set text(font: "New Computer Modern", size: 9.5pt)
    #align(center)[#counter(page).display("1")]
  ],
)

#set text(
  font: {body_font},
  lang: "{lang}",
  region: "{region}",
{cjk_spacing}  size: 10.5pt,
  fill: black,
)

#set par(
  justify: true,
  leading: 0.84em,
  spacing: 1.05em,
  first-line-indent: (amount: {indent}, all: {indent_all}),
)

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
    block(sticky: true, above: 1.35em, below: 0.75em)[#text(size: 13.5pt)[#it]]
  }} else if it.level == 2 {{
    block(sticky: true, above: 1.05em, below: 0.55em)[#text(size: 11.5pt)[#it]]
  }} else {{
    block(sticky: true, above: 0.85em, below: 0.45em)[#text(size: 10.5pt)[#it]]
  }}
}}

#show strong: set text(font: {bold_font}, weight: "bold")
#show math.equation: set text(font: {math_font}, size: 10.5pt)
#show math.equation.where(block: true): set block(above: 0.85em, below: 0.85em)
#show raw: set text(font: {raw_font}, size: 9pt)
#show figure.where(kind: table): set block(above: 0.95em, below: 0.95em, breakable: true)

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
  inset: (left: 0.85em, y: 0.15em),
  stroke: (left: 1.2pt + luma(200)),
  above: 0.65em,
  below: 0.85em,
)[
  #set par(first-line-indent: (amount: {indent}, all: false), leading: 0.78em)
  #set text(size: 9.4pt, fill: luma(50))
  #text(font: {proof_font}, weight: "bold", fill: luma(30))[#head.]#h(0.45em)#body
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
  #set par(first-line-indent: 0em, leading: 0.78em)
  #set text(font: {body_font}, size: 9.8pt, fill: rgb("#1E293B"))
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
