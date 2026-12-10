"""Timing budgets for scans over text a model wrote (`spec/NFR.md`).

Each test here is the runtime half of a cost claim whose other half is a Lean theorem: the
theorem bounds the steps of a model of the scan, the test times the real one. A budget is the
larger of a fixed floor and a multiple of a baseline measured on the same machine in the same
run. On ordinary machines the floor decides; on a much slower one the baseline raises it. The
floor is far above the linear scan's time and far below the quadratic one's, so the test fails
on a change of shape (linear to quadratic), not of speed.
"""

from __future__ import annotations

import re
import time
from collections.abc import Callable

from logic.workflows.named_files import path_tokens

#: Text this long, of a shape that made the scan before #118 slow: 8 to 10 s each for `a`, `/`
#: and `a/` on one laptop, against a few thousandths of a second now. (`a.` was never slow; it
#: is here as a shape where the extension alternative matches.)
SIZE = 50_000

#: Pumped inputs: one piece repeated (Weideman et al., CIAA 2016: a backtracking matcher's
#: worst cases are a prefix, a pumped string, and a suffix that makes the match fail).
PIECES = ["a", "/", "a/", "-/", "../", "a.", ".", "a-"]


def _seconds(scan: Callable[[str], object], text: str) -> float:
    started = time.perf_counter()
    scan(text)
    return time.perf_counter() - started


def _baseline(text: str) -> float:
    """One linear pass over *text* with `re`: what a single scan of it costs on this machine."""
    run = re.compile(r"[\w./-]+")
    return min(_seconds(run.findall, text) for _ in range(3))


def test_path_tokens_time_grows_with_the_length_of_the_text():
    """CODE.path-tokens-linear, measured: `path_tokens` on 50,000 characters of each pumped
    shape takes at most the time of 200 single passes over the same text (at least 0.5 s, at
    most 30 s); in practice the 0.5 s floor. The new scan takes about 10 ms or less here; before #118
    the slow shapes took 8 to 10 s each on one laptop."""
    for piece in PIECES:
        text = (piece * SIZE)[:SIZE]
        budget = min(30.0, max(0.5, 200 * _baseline(text)))
        took = min(_seconds(path_tokens, text) for _ in range(2))
        assert took < budget, f"{piece!r} * {SIZE}: {took:.2f} s, budget {budget:.2f} s"
