"""Whether a Python file the model just wrote still parses (DR-085).

A small model's edit can leave a file it never runs again unparseable: one
qwen3.5-4b run ended with ``agent.py`` failing on an unmatched ``)`` and
reported the work done. Saying so in the write's own result lets the model fix
it while it still knows what it changed. The write itself still happens; this
only reports.
"""

from __future__ import annotations

import re
import warnings
from pathlib import Path

_DEFINED = re.compile(r"^[ \t]*(?:async[ \t]+def|def|class)[ \t]+(\w+)", re.MULTILINE)
#: Names listed when a write drops definitions.
_SHOWN_NAMES = 10


def python_problem(target: Path, text: str) -> str:
    """A sentence to append to a write's result, or ``""`` when all is well."""
    if target.suffix != ".py":
        return ""
    try:
        with warnings.catch_warnings():
            warnings.simplefilter("ignore")
            compile(text, str(target), "exec", dont_inherit=True)
    except SyntaxError as exc:
        where = f" at line {exc.lineno}" if exc.lineno else ""
        return (
            f". Warning: {target.name} no longer parses as Python "
            f"(SyntaxError{where}: {exc.msg}); fix it before going on"
        )
    except (ValueError, MemoryError, RecursionError):
        return ""
    return ""


def dropped_definitions(target: Path, before: str, after: str) -> str:
    """A sentence naming the functions and classes a write left out, or "".

    Read from the text, not parsed: the file often does not parse at that
    moment. One gemma4:e4b run replaced a class and lost two of its methods,
    then spent its remaining rounds editing text that was gone (DR-085).
    """
    if target.suffix != ".py":
        return ""
    kept = set(_DEFINED.findall(after))
    lost = [name for name in dict.fromkeys(_DEFINED.findall(before)) if name not in kept]
    if not lost:
        return ""
    names = ", ".join(lost[:_SHOWN_NAMES]) + (", ..." if len(lost) > _SHOWN_NAMES else "")
    return (
        f". Note: {target.name} no longer defines {names}; if you did not mean "
        "to remove or rename that, put it back"
    )
