"""Differential tests between the Lean model (`spec/`) and the Python it mirrors.

The model runs as one long-lived `autose-model` process per test session. Tests are skipped
when it has not been built (`cd spec && lake build`) or when Hypothesis is not installed.
"""

from __future__ import annotations

import json
import subprocess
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
