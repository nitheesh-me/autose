"""Syntax colouring for Python and Lean, done once at generation time.

A small regex tokenizer per language: comments, strings, numbers, keywords, names that
are called. No grammar for Lean ships with highlight.js or Prism, and Python's own needs
are as simple, so neither library is vendored. Output is one HTML string per source line,
with spans closed at line ends so each line can sit in its own table row.
"""

from __future__ import annotations

import html
import re
from collections.abc import Callable

PY_KEYWORDS = {"False", "None", "True", "and", "as", "assert", "async", "await", "break", "class", "continue", "def", "del", "elif", "else", "except", "finally", "for", "from", "global", "if", "import", "in", "is", "lambda", "nonlocal", "not", "or", "pass", "raise", "return", "try", "while", "with", "yield", "match", "case"}
PY_BUILTINS = {"len", "range", "isinstance", "str", "int", "float", "bool", "list", "dict", "set", "tuple", "min", "max", "sum", "any", "all", "sorted", "print", "open", "super", "type", "getattr", "setattr", "hasattr", "object", "enumerate", "zip", "map", "filter", "repr", "round", "abs", "iter", "next", "frozenset", "bytes", "Exception", "ValueError", "TypeError", "KeyError", "OSError", "RuntimeError"}
LEAN_KEYWORDS = {"theorem", "lemma", "def", "abbrev", "instance", "structure", "inductive", "class", "where", "deriving", "fun", "match", "with", "if", "then", "else", "let", "in", "have", "show", "from", "by", "do", "return", "for", "at", "calc", "namespace", "end", "section", "open", "variable", "private", "protected", "noncomputable", "partial", "example", "mutual", "termination_by", "decreasing_by", "Type", "Prop", "Sort", "extends"}
LEAN_TACTICS = {"intro", "intros", "simp", "simp_all", "omega", "decide", "rfl", "exact", "apply", "refine", "cases", "rcases", "obtain", "induction", "constructor", "unfold", "rw", "rwa", "subst", "split", "contradiction", "exfalso", "trivial", "assumption", "use", "exists", "left", "right", "funext", "congr", "ext", "linarith", "aesop", "norm_num", "all_goals", "any_goals", "first", "repeat", "try", "native_decide", "grind"}

PY_TOKEN = re.compile(r"""
  (?P<comment>\#[^\n]*)
| (?P<string>[rRbBuUfF]{0,2}(?:\"\"\"[\s\S]*?\"\"\"|'''[\s\S]*?'''|"(?:\\.|[^"\\\n])*"|'(?:\\.|[^'\\\n])*'))
| (?P<number>\b\d[\d_]*(?:\.\d+)?(?:[eE][+-]?\d+)?\b)
| (?P<deco>@[\w.]+)
| (?P<name>[A-Za-z_]\w*)
""", re.VERBOSE)

LEAN_TOKEN = re.compile(r"""
  (?P<comment>--[^\n]*|/-[\s\S]*?-/)
| (?P<string>"(?:\\.|[^"\\])*")
| (?P<number>\b\d+(?:\.\d+)?\b)
| (?P<attr>@\[[^\]]*\])
| (?P<name>[A-Za-z_α-ωΑ-Ω][\w'!?.₀-₉]*)
| (?P<symbol>[←-⇿∀-⋿¬⟨⟩≤≥≠λ]+)
""", re.VERBOSE)


def _spans(text: str, pattern: re.Pattern[str],
           classify: Callable[[re.Match[str], str], str]) -> list[tuple[str, str]]:
    out: list[tuple[str, str]] = []
    pos = 0
    for m in pattern.finditer(text):
        if m.start() > pos:
            out.append(("", text[pos:m.start()]))
        out.append((classify(m, text), m.group(0)))
        pos = m.end()
    if pos < len(text):
        out.append(("", text[pos:]))
    return out


def _py_class(m: re.Match[str], text: str) -> str:
    kind = m.lastgroup or ""
    if kind != "name":
        return {"comment": "c", "string": "s", "number": "n", "deco": "d"}.get(kind, "")
    word = m.group(0)
    if word in PY_KEYWORDS:
        return "k"
    if word in ("self", "cls"):
        return "v"
    if word in PY_BUILTINS:
        return "b"
    if text[m.end():m.end() + 1] == "(":
        return "f"
    return ""


def _lean_class(m: re.Match[str], text: str) -> str:
    kind = m.lastgroup or ""
    if kind != "name":
        return {"comment": "c", "string": "s", "number": "n", "attr": "d",
                "symbol": "o"}.get(kind, "")
    word = m.group(0)
    if word in LEAN_KEYWORDS:
        return "k"
    if word in LEAN_TACTICS:
        return "t"
    if word[:1].isupper():
        return "y"
    return ""


def _to_lines(tokens: list[tuple[str, str]]) -> list[str]:
    lines: list[str] = [""]
    for cls, text in tokens:
        parts = text.split("\n")
        for i, part in enumerate(parts):
            if i:
                lines.append("")
            if part:
                esc = html.escape(part, quote=False)
                lines[-1] += f'<span class="{cls}">{esc}</span>' if cls else esc
    return lines


def python_lines(source_lines: list[str]) -> list[str]:
    return _pad(_to_lines(_spans("\n".join(source_lines), PY_TOKEN, _py_class)),
                len(source_lines))


def lean_lines(source_lines: list[str]) -> list[str]:
    return _pad(_to_lines(_spans("\n".join(source_lines), LEAN_TOKEN, _lean_class)),
                len(source_lines))


def _pad(lines: list[str], n: int) -> list[str]:
    return (lines + [""] * n)[:n]
