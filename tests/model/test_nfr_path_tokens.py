"""The cost model of `path_tokens` (`spec/AutoSEModel/NFR/`) matches the regexes it stands for.

`AutoSE.NFR.PathTokens` proves a step bound for a backtracking matcher run on hand-written
transcriptions of `_RUN` and `_PATH_LIKE`. The bound is only about the real scan if the
transcriptions match what Python's `re` matches, so this compares the two on generated text:
the new scan against `path_tokens`, and the old pattern (before #118) against `re.findall`.
The steps themselves cannot be compared with `re`; `tests/test_nfr_timing.py` times the real
scan instead. Text is ASCII: the model's `\\w` is ASCII, Python's is Unicode.
"""

from __future__ import annotations

import re

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.workflows.named_files import path_tokens  # noqa: E402

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=400, deadline=None)

#: `_PATH_LIKE` before #118, run with `findall` over the whole text.
OLD_PATH_LIKE = re.compile(r"[\w./-]*\w\.\w+")

WORDS = ["calc.py", "src/app/main.ts", "scripts/deploy", "Makefile", "MyMakefile", "Makefile-old",
         ".env", "config/.env", ".env.local", "./bin/run", "a/b/", "v1.2", "x-.cfg", "e.g.", "run",
         "and/or", "Dockerfile/x", "-", "/", "//", "../", "a.b.c", "Pipfile", "GNUmakefile"]
TEXT = st.one_of(
    st.lists(st.sampled_from(WORDS), max_size=6).map(" ".join),
    st.lists(st.sampled_from(WORDS), max_size=4).map("".join),
    st.text(alphabet="ab_9./- (M", max_size=40),
    st.builds(lambda piece, n, tail: piece * n + tail,
              st.sampled_from(["a", "/", "a/", "-/", "../", "a.", "a ", "a-"]),
              st.integers(0, 60), st.sampled_from(["", ".py", "/x", "Makefile", "."])),
)


@mirrors("logic.workflows.named_files.path_tokens")
@SETTINGS
@given(text=TEXT)
def test_costed_scan_finds_what_path_tokens_finds(model, text):
    assert model("nfr_path_tokens", text=text)["tokens"] == path_tokens(text)


@SETTINGS
@given(text=TEXT)
def test_engine_on_the_old_pattern_finds_what_re_finds(model, text):
    assert model("nfr_findall_old", text=text)["tokens"] == OLD_PATH_LIKE.findall(text)


@pytest.mark.parametrize("piece", ["a", "/", "a/", "-/", "../", "a.", "a "])
def test_steps_on_pumped_text(model, piece):
    """A wiring check of `nfr_path_tokens`' step count against `path_tokens_linear`'s bound, on
    pumped inputs. It re-checks what is proved; it is here so the JSON case cannot drift."""
    for n in (50, 100, 200):
        text = piece * n
        new = model("nfr_path_tokens", text=text)["steps"]
        assert new <= 154 * len(text) + 1  # path_tokens_linear


def test_old_steps_grow_with_the_square(model):
    """`old_scan_quadratic`: doubling a run of letters about quadruples the old scan's steps."""
    old_short = model("nfr_findall_old", text="a" * 100)["steps"]
    old_long = model("nfr_findall_old", text="a" * 200)["steps"]
    assert old_long >= 3 * old_short  # old_scan_quadratic: about 3.95 times the steps
