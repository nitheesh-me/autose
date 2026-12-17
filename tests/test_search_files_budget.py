"""`search_files` matches in a child process with a time budget (GHSA-p6jh-83vx-6xxf).

The pattern is the model's. Python's `re` backtracks and holds the GIL, so a pattern such as
`(a+)+$` on a line of letters froze the whole process, the dashboard's Stop included, for as long
as the match took: hours, for forty letters. The lines are now matched in a child process that is
killed once it has made no progress for `SEARCH_STALL_SECONDS`, or has run for
`SEARCH_TIMEOUT_SECONDS` (the stall limit applies once the child has started). These tests check that both hold, that a long search that keeps
progressing is not cut short, that the process stays responsive meanwhile, that the child does
not outlive the call, and that an ordinary search returns what the in-process search returned.
"""

from __future__ import annotations

import os
import re
import subprocess
import threading
import time
from pathlib import Path

import pytest
from hypothesis import HealthCheck, given, settings
from hypothesis import strategies as st

from logic.common.tools import filesystem
from logic.common.tools.filesystem import _search_candidates, search_files
from logic.common.workspace import Workspace

#: Forty letters: about a day and a half for `re` on `(a+)+$`.
_HOPELESS = "a" * 40 + "!\n"


def test_a_backtracking_pattern_ends_within_the_budget(tmp_path, monkeypatch):
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 1.0)
    (tmp_path / "notes.txt").write_text("first a line\n" + _HOPELESS)
    start = time.perf_counter()
    result = search_files("(a+)+$|first", workspace=Workspace(tmp_path))
    assert time.perf_counter() - start < 10
    # What was found before the budget ran out is kept, and the model is told why it stopped.
    assert "notes.txt:1: first a line" in result
    assert "search stopped" in result


def test_the_default_budget_is_a_few_seconds(tmp_path):
    (tmp_path / "notes.txt").write_text(_HOPELESS)
    start = time.perf_counter()
    result = search_files("(a+)+$", workspace=Workspace(tmp_path))
    assert time.perf_counter() - start < filesystem.SEARCH_STALL_SECONDS + 10
    assert "search stopped" in result


def test_the_overall_ceiling_holds_while_each_line_progresses(tmp_path, monkeypatch):
    """A slow line in each of many files: each file reports progress, the ceiling ends it."""
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 5.0)
    monkeypatch.setattr(filesystem, "SEARCH_TIMEOUT_SECONDS", 1.5)
    for n in range(40):
        (tmp_path / f"f{n:02}.txt").write_text("a" * 21 + "!\n")  # about 0.2 s each
    start = time.perf_counter()
    result = search_files("(a+)+$", workspace=Workspace(tmp_path))
    assert time.perf_counter() - start < 6
    assert "search stopped" in result


def test_the_ceiling_holds_while_lines_pour_in(tmp_path, monkeypatch):
    """A child that writes faster than the caller reads (many matches and a large
    `max_results` do this) must still be stopped at the ceiling: it is checked on every line,
    not only when none is waiting. Here a stand-in child writes progress lines for 8 s."""
    monkeypatch.setattr(filesystem, "SEARCH_TIMEOUT_SECONDS", 1.0)
    flood = (
        "import sys, time\n"
        "end = time.monotonic() + 8\n"
        "while time.monotonic() < end:\n"
        "    sys.stdout.write('.\\n' * 1000)\n"
    )
    monkeypatch.setattr(filesystem, "_MATCHER", flood)
    (tmp_path / "notes.txt").write_text("needle\n")
    start = time.perf_counter()
    result = search_files("needle", workspace=Workspace(tmp_path))
    assert time.perf_counter() - start < 5
    assert "search stopped" in result


def test_a_long_search_that_progresses_is_not_cut_short(tmp_path, monkeypatch):
    """Many files, none slow: the stall limit is per bit of progress, not for the whole search,
    which here takes longer than the limit (about 3 s against 1 s)."""
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 1.0)
    for n in range(400):
        (tmp_path / f"f{n:03}.txt").write_text("x = 1 + y * z\n" * 10_000 + "needle\n")
    start = time.perf_counter()
    result = search_files(r"\by\s*\*\s*w\b|ne+dle", max_results=1000, workspace=Workspace(tmp_path))
    assert time.perf_counter() - start > 1.0
    assert "search stopped" not in result
    assert result.count(":10001: needle") == 400


def test_a_slow_start_is_not_taken_for_a_stall(tmp_path, monkeypatch):
    """Starting Python can be slow on a busy machine: the stall limit counts from the child's
    first word, and starting has `SEARCH_START_SECONDS`."""
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 0.5)
    monkeypatch.setattr(filesystem, "_MATCHER", "import time\ntime.sleep(2)\n" + filesystem._MATCHER)
    (tmp_path / "notes.txt").write_text("needle\n")
    result = search_files("needle", workspace=Workspace(tmp_path))
    assert result == "notes.txt:1: needle"


@pytest.mark.skipif(not hasattr(os, "mkfifo"), reason="named pipes are POSIX")
def test_a_named_pipe_is_skipped_not_waited_on(tmp_path, monkeypatch):
    """Opening a named pipe blocks until something writes to it; the search skips it."""
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 2.0)
    os.mkfifo(tmp_path / "a_pipe.txt")
    (tmp_path / "b_notes.txt").write_text("needle\n")
    start = time.perf_counter()
    result = search_files("needle", workspace=Workspace(tmp_path))
    assert time.perf_counter() - start < 2
    assert result == "b_notes.txt:1: needle"


def test_the_child_does_not_outlive_the_call(tmp_path, monkeypatch):
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 0.5)
    children: list[subprocess.Popen] = []
    real = subprocess.Popen

    def spy(*args, **kwargs):
        children.append(real(*args, **kwargs))
        return children[-1]

    monkeypatch.setattr(filesystem.subprocess, "Popen", spy)
    (tmp_path / "notes.txt").write_text(_HOPELESS)
    search_files("(a+)+$", workspace=Workspace(tmp_path))
    assert len(children) == 1 and children[0].returncode is not None


def test_the_process_stays_responsive_during_a_search(tmp_path, monkeypatch):
    """The dashboard's server must still run while a search does, to deliver a Stop."""
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 2.0)
    (tmp_path / "notes.txt").write_text(_HOPELESS)
    worker = threading.Thread(
        target=search_files, args=("(a+)+$",), kwargs={"workspace": Workspace(tmp_path)}
    )
    last, longest = time.perf_counter(), 0.0
    worker.start()
    while worker.is_alive():
        time.sleep(0.01)
        now = time.perf_counter()
        longest, last = max(longest, now - last), now
    worker.join()
    assert longest < 0.5


def test_the_budget_is_not_a_tool_argument():
    """A model may send any argument the handler takes (GHSA-r238-5fvh-pr53): none lifts it."""
    from logic.common.tools import catalog_subset

    tool = catalog_subset("search_files")["search_files"]
    assert set(tool.parameters) == {"text", "directory", "file_pattern", "max_results"}
    import inspect

    assert set(inspect.signature(search_files).parameters) == {
        "text", "directory", "file_pattern", "max_results", "workspace"
    }


# -- The same results as before, for patterns that finish ----------------------------------------


def _old_search(text, directory, file_pattern, max_results, workspace):
    """`search_files` before the fix, in process (the part after the argument checks)."""
    root = workspace.resolve(directory)
    regex = re.compile(text, re.IGNORECASE)
    cap = max(1, int(max_results))
    results: list[str] = []
    for filepath in _search_candidates(root, file_pattern):
        content = filepath.read_text(encoding="utf-8", errors="replace")
        for number, line in enumerate(content.splitlines(), start=1):
            if not regex.search(line):
                continue
            results.append(f"{workspace.display(filepath)}:{number}: {line.rstrip()}")
            if len(results) >= cap:
                results.append(f"... (results capped at {cap})")
                return "\n".join(results)
    return "\n".join(results) if results else f"No matches for '{text}' in {directory}"


_line = st.text(alphabet="abAB x\t\r{}é ", max_size=12)
_files = st.dictionaries(
    st.sampled_from(["a.py", "b.txt", "sub/c.py", "sub/deep/D.md", "ü.py"]),
    st.lists(_line, max_size=6).map("\n".join),
    max_size=4,
)


@settings(max_examples=40, deadline=None, suppress_health_check=[HealthCheck.function_scoped_fixture])
@given(
    files=_files,
    pattern=st.sampled_from(["a", "ab", "^b", "x$", "[{}]", "é", "A+B", "b|x", "\\s"]),
    directory=st.sampled_from([".", "sub", "a.py"]),
    file_pattern=st.sampled_from(["*", "*.py", "*.PY", "*.md"]),
    max_results=st.integers(1, 6),
)
def test_a_search_finds_what_it_found_in_process(
    tmp_path_factory, files, pattern, directory, file_pattern, max_results
):
    root = tmp_path_factory.mktemp("ws")
    for name, content in files.items():
        path = Path(root, name)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content.encode("utf-8"))
    workspace = Workspace(root)
    if not workspace.resolve(directory).exists():
        return
    assert search_files(
        pattern, directory=directory, file_pattern=file_pattern, max_results=max_results,
        workspace=workspace,
    ) == _old_search(pattern, directory, file_pattern, max_results, workspace)


@pytest.mark.skipif(os.name != "posix", reason="RLIMIT_CPU is POSIX only")
def test_the_kernel_ends_a_child_its_parent_can_no_longer_kill(tmp_path, monkeypatch):
    """When AutoSE is killed outright its own kill never comes; the child's CPU limit ends the
    match anyway. Here the parent waits far longer than the limit, so only the limit ends it."""
    monkeypatch.setattr(filesystem, "_child_cpu_seconds", lambda: 1)
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 60.0)
    (tmp_path / "notes.txt").write_text(_HOPELESS)
    start = time.perf_counter()
    result = search_files("(a+)+$", workspace=Workspace(tmp_path))
    assert time.perf_counter() - start < 20
    assert result.startswith("Error: the search could not run")


def test_a_long_matching_line_costs_what_it_holds(tmp_path, monkeypatch):
    """The reader joins a line's pieces once its newline comes; it used to re-split everything
    read so far on every 64 KiB, so a 50 MB line passed the stall limit."""
    monkeypatch.setattr(filesystem, "SEARCH_STALL_SECONDS", 3.0)
    (tmp_path / "big.txt").write_text("x" * 40_000_000 + "\n")
    result = search_files("x", workspace=Workspace(tmp_path))
    assert result.startswith("big.txt:1: xxx")
    assert "search stopped" not in result


def test_a_thread_that_cannot_start_still_has_the_child_killed(tmp_path, monkeypatch):
    (tmp_path / "notes.txt").write_text(_HOPELESS)
    started: list[subprocess.Popen] = []
    real_popen = subprocess.Popen

    def popen(*args, **kwargs):
        child = real_popen(*args, **kwargs)
        started.append(child)
        return child

    def refuse(self):
        raise RuntimeError("can't start new thread")

    monkeypatch.setattr(filesystem.subprocess, "Popen", popen)
    monkeypatch.setattr(threading.Thread, "start", refuse)
    with pytest.raises(RuntimeError):
        search_files("(a+)+$", workspace=Workspace(tmp_path))
    assert started and started[0].poll() is not None


def test_a_backtracking_search_leaves_the_process_responsive(tmp_path):
    """DR-030.c901, fixed (GHSA-p6jh-83vx-6xxf) — `AutoSE.Tools.SearchBound.search_bounded`.

    `(a+)+$` on a line of 25 letters `a` and a `!` takes a few seconds in `re` (each letter more
    doubles it), and `re` holds the GIL throughout. Another thread (the dashboard's server, which
    has to receive a Stop) should still get to run every few milliseconds.
    """
    import threading
    import time

    from logic.common.tools.filesystem import search_files

    (tmp_path / "notes.txt").write_text("a" * 25 + "!\n")
    worker = threading.Thread(
        target=search_files, args=("(a+)+$",), kwargs={"workspace": Workspace(tmp_path)}, daemon=True
    )
    last, longest = time.perf_counter(), 0.0
    worker.start()
    while worker.is_alive():
        time.sleep(0.01)
        now = time.perf_counter()
        longest, last = max(longest, now - last), now
    assert longest < 1.0
