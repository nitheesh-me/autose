"""Differential tests between the Lean model (`spec/`) and the Python it mirrors.

The model runs as one long-lived `autose-model` process per test session. Tests are skipped
when it has not been built (`cd spec && lake build`) or when Hypothesis is not installed.
"""

from __future__ import annotations

import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

BINARY = Path(__file__).resolve().parents[2] / "spec" / ".lake" / "build" / "bin" / "autose-model"


def mirrors(python_name: str):
    """Mark a test as checking the Lean mirror of *python_name* (read by scripts/trace.py)."""
    return pytest.mark.mirrors(python_name)


class Model:
    def __init__(self) -> None:
        self._proc = subprocess.Popen(
            [str(BINARY)], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
        )

    def __call__(self, fn: str, **arguments: object) -> object:
        assert self._proc.stdin and self._proc.stdout
        self._proc.stdin.write(json.dumps({"fn": fn, **arguments}) + "\n")
        self._proc.stdin.flush()
        reply = json.loads(self._proc.stdout.readline())
        if "error" in reply:
            raise AssertionError(f"model error: {reply['error']}")
        return reply["ok"]

    def close(self) -> None:
        self._proc.kill()


@pytest.fixture(scope="session")
def model():
    if not BINARY.exists():
        pytest.skip("the Lean model is not built (cd spec && lake build)")
    m = Model()
    yield m
    m.close()


def pytest_configure(config: pytest.Config) -> None:
    config.addinivalue_line("markers", "mirrors(name): differential test of a Lean mirror")


#: Set by `scripts/correspondence.py`'s coverage run: where to write the exceptions each `try`
#: in `src/` dispatched, so the strict gate can tell which types of an `except (A, B)` arm
#: were caught (coverage.py only knows that the arm's lines ran).
_CAUGHT_FILE = os.environ.get("AUTOSE_CAUGHT")
_SRC = str(Path(__file__).resolve().parents[2] / "src") + os.sep
_caught: dict[str, dict[int, set[tuple[str, ...]]]] = {}


def _dispatch_line(code, offset: int) -> int | None:
    """The line of the first instruction at or after *offset* that has one: the `except`
    line an exception is dispatched from."""
    return min(((start, line) for start, end, line in code.co_lines()
                if end > offset and line is not None), default=(0, None))[1]


def _handled(code, offset: int, exception: BaseException) -> None:
    if not code.co_filename.startswith(_SRC):
        return
    line = _dispatch_line(code, offset)
    if line is not None:
        mro = tuple(cls.__name__ for cls in type(exception).__mro__)
        _caught.setdefault(code.co_filename, {}).setdefault(line, set()).add(mro)


def _start_recording() -> None:
    monitoring = sys.monitoring
    tool = next(t for t in (4, 3) if monitoring.get_tool(t) is None)
    monitoring.use_tool_id(tool, "autose-caught")
    monitoring.register_callback(tool, monitoring.events.EXCEPTION_HANDLED, _handled)
    monitoring.set_events(tool, monitoring.events.EXCEPTION_HANDLED)


def pytest_sessionstart(session: pytest.Session) -> None:
    if _CAUGHT_FILE and hasattr(sys, "monitoring"):
        _start_recording()


def pytest_sessionfinish(session: pytest.Session) -> None:
    if _CAUGHT_FILE and hasattr(sys, "monitoring"):
        Path(_CAUGHT_FILE).write_text(json.dumps({
            name: {str(line): sorted(list(m) for m in seen) for line, seen in lines.items()}
            for name, lines in _caught.items()}), encoding="utf-8")
