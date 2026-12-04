"""Build the Lean package and audit every exported theorem's kernel dependencies."""

from graphlib import TopologicalSorter
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib


ROOT = Path(__file__).resolve().parent
ALLOWED_IMPORTS = {"Init", "Std"}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(r"\b(?:sorry|admit|axiom|native_decide)\b")
TOKEN_START = re.compile(r'--|/-|r(\#*)"|"')
QUOTED = re.compile(r'"(?:[^"\\]|\\.)*"', re.DOTALL)
REPORT = re.compile(r"^'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])$", re.M)


def lean_code(source):
    """Mask comments and strings, preserving newlines for locations and declarations."""
    parts = []
    cursor = 0
    while match := TOKEN_START.search(source, cursor):
        start = match.start()
        parts.append(source[cursor:start])
        cursor = match.end()
        if match.group() == "--":
            end = source.find("\n", cursor)
            cursor = len(source) if end == -1 else end
        elif match.group() == "/-":
            depth = 1
            while depth:
                delimiter = re.search(r"/-|-/", source[cursor:])
                if delimiter is None:
                    raise ValueError("未闭合的 Lean 块注释")
                depth += 1 if delimiter.group() == "/-" else -1
                cursor += delimiter.end()
        elif match[1] is not None:
            end = source.find('"' + match[1], cursor)
            if end == -1:
                raise ValueError("未闭合的 Lean 原始字符串")
            cursor = end + 1 + len(match[1])
        else:
            quoted = QUOTED.match(source, start)
            if quoted is None:
                raise ValueError("未闭合的 Lean 字符串")
            cursor = quoted.end()
        parts.append(re.sub(r"[^\n]", " ", source[start:cursor]))
    return "".join(parts) + source[cursor:]


def check_sources():
    config = tomllib.loads((ROOT / "lakefile.toml").read_text(encoding="utf-8"))
    if config.get("require"):
        raise ValueError("Lean 包只依赖工具链自带的标准库")
    sources = {
        ".".join(path.relative_to(ROOT).with_suffix("").parts): lean_code(path.read_text(encoding="utf-8"))
        for path in sorted(ROOT.glob("TMAM/**/*.lean")) + [ROOT / "TMAM.lean"]
    }
    imports = {}
    theorems = set()
    for module, source in sources.items():
        if match := FORBIDDEN.search(source):
            line = source.count("\n", 0, match.start()) + 1
            raise ValueError(f"{module}:{line} 使用禁用记号 {match[0]}")
        dependencies = re.findall(r"^\s*(?:public\s+|private\s+)?import\s+([^\s]+)", source, re.M)
        for name in dependencies:
            if name not in sources and name.split(".", 1)[0] not in ALLOWED_IMPORTS:
                raise ValueError(f"{module} 导入未声明的模块 {name}")
        imports[module] = set(dependencies) & sources.keys()
        theorems.update("TMAM." + name for name in re.findall(
            r"^(?:@\[[^\n]*\]\s*)?(?:theorem|lemma)\s+(\w+)", source, re.M))
    order = tuple(TopologicalSorter(imports).static_order())
    audit = re.findall(r"^#print axioms (TMAM\.\w+)$", sources["TMAM.Audit"], re.M)
    if not audit or len(audit) != len(set(audit)) or set(audit) != theorems:
        raise ValueError(f"公理审计名单与公开定理有差异：{sorted(theorems ^ set(audit))}")
    return order, theorems


def check_links():
    for path in sorted(ROOT.rglob("*.md")):
        if ".lake" in path.relative_to(ROOT).parts:
            continue
        for href in re.findall(r"\]\(([^)\s]+)\)", path.read_text(encoding="utf-8")):
            if "://" in href:
                continue
            file, _, anchor = href.partition("#")
            target = path.parent / file if file else path
            if not target.exists():
                raise ValueError(f"{path.name} 的链接不存在：{href}")
            if anchor and target.is_file():
                text = target.read_text(encoding="utf-8")
                anchors = set(re.findall(r'id=["\']([^"\']+)["\']', text))
                anchors.update(re.sub(r"[^\w -]", "", line.lower()).replace(" ", "-")
                               for line in re.findall(r"^#+ (.+)$", text, re.M))
                if anchor not in anchors:
                    raise ValueError(f"{path.name} 的锚点不存在：{href}")


def verify():
    order, theorems = check_sources()
    check_links()
    print(f"源码、导入及文档检查通过，{len(order)} 个模块", flush=True)
    env = os.environ.copy()
    elan = Path.home() / ".elan" / "bin"
    env["PATH"] = os.pathsep.join((str(elan), env.get("PATH", "")))
    lake_exe = elan / ("lake.exe" if os.name == "nt" else "lake")
    env["LEAN_NUM_THREADS"] = "1"

    def lake(*args, capture=False, timeout=90):
        return subprocess.run([str(lake_exe), "--wfail", *args], cwd=ROOT, env=env, check=True,
                              timeout=timeout, text=True, encoding="utf-8", capture_output=capture,
                              creationflags=getattr(subprocess, "CREATE_NO_WINDOW", 0))

    # Finish each module before requesting another so independent modules cannot build concurrently.
    for module in order:
        if module != "TMAM.Audit":
            # Kernel replay covers every admissible column at heights one through five.
            timeout = 900 if module == "TMAM.HalfFourFive" else 90
            lake("build", f"+{module}", timeout=timeout)
    lake("build")
    output = lake("env", "lean", "-j", "1", "TMAM/Audit.lean", capture=True).stdout
    print(output, end="", flush=True)
    reports = REPORT.findall(output)
    if len(reports) != len(theorems) or {name for name, _ in reports} != theorems:
        raise ValueError("Lean 未返回完整的公理审计报告")
    for name, axioms in reports:
        unexpected = {item.strip() for item in axioms.split(",") if item.strip()} - ALLOWED_AXIOMS
        if unexpected:
            raise ValueError(f"{name} 依赖白名单外公理：{sorted(unexpected)}")
    print(f"构建及 {len(reports)} 项公理审计通过。")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    sys.stderr.reconfigure(encoding="utf-8")
    try:
        verify()
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        if isinstance(error, subprocess.CalledProcessError) and error.stdout:
            print(error.stdout, end="", file=sys.stderr)
        if isinstance(error, subprocess.CalledProcessError) and error.stderr:
            print(error.stderr, end="", file=sys.stderr)
        sys.exit(str(error))
