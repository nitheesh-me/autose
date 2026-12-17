"""Differential tests: `AutoSE.Tools.ReadOnly` against the read-only shell in
`logic.common.tools.shell` (#59)."""

from __future__ import annotations

import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

from logic.common.tools import shell

from .conftest import mirrors

_WORDS = ["ls", "cat", "grep", "git", "log", "status", "find", "-delete", "-name", "tree", "-aR",
          "-o", "file", "-C", "rg", "--pre=sh", "--outp=x", "--output", "python3", "--version",
          "-V", "make", "npm", "a.py", "x", "", "-Ovim", "--", "show", "ls-files", "pwd",
          "--show-signature", "--show-s", "--format=%GS", "%G", "-z", "-bZ", "--uncomp",
          "-f", "-rnf", "--file", "--fil", "--files-from", "--exclude-from", "--files0-from",
          "-files0-from", "--fromfile", "wc", "-p", "--help", "--he", "--preserve"]
_PIECES = _WORDS + [" ", "  ", "\t", "|", "||", "&&", "&", ";", "'", '"', "'a b'", '"c d"',
                    ">", "<", "$", "`", "*", "?", "[", "]", "{", "}", "(", ")", "\\", "~", "#",
                    "!", "\n", "\r", "=", "-"]

_commands = st.lists(st.sampled_from(_PIECES), max_size=12).map("".join)
_spaced = st.lists(st.sampled_from(_PIECES), max_size=10).map(" ".join)


@mirrors("logic.common.tools.shell.read_only_refusal")
@mirrors("logic.workflows.stages._reading_shell")
@settings(max_examples=400)
@given(command=st.one_of(_commands, _spaced))
def test_read_only_refusal(model, command):
    assert model("readonly_refusal", command=command) == shell.read_only_refusal(command)


@mirrors("logic.common.tools.shell._read_only_segments")
@settings(max_examples=400)
@given(command=st.one_of(_commands, _spaced))
def test_read_only_segments(model, command):
    got = shell._read_only_segments(command)
    expected = {"refused": got} if isinstance(got, str) else {"segments": got}
    assert model("readonly_segments", command=command) == expected


@mirrors("logic.common.tools.shell._segment_refusal")
@settings(max_examples=300)
@given(words=st.lists(st.sampled_from(_WORDS), min_size=1, max_size=5))
def test_segment_refusal(model, words):
    command = " ".join(f"'{w}'" for w in words)
    assert model("readonly_refusal", command=command) == shell._segment_refusal(words)


def test_read_only_tables(model):
    facts = model("readonly_facts")
    assert set(facts["programs"]) == shell.READ_ONLY_PROGRAMS
    assert set(facts["git"]) == shell.READ_ONLY_GIT
    assert set(facts["find_writes"]) == shell._FIND_WRITES
    # Every program on the list: an entry Lean has and Python lacks (or the reverse) fails.
    assert {p: tuple(o) for p, o in facts["options"] if o} == shell._OPTIONS_THAT_WRITE
    assert {p: s for p, s in facts["short"] if s} == shell._SHORT_OPTIONS_THAT_WRITE
    assert dict(facts["refused_chars"]) == shell._UNQUOTED_REFUSED


@mirrors("logic.workflows.stages._reading_shell")
@settings(max_examples=100)
@given(command=st.one_of(_commands, _spaced), stage=st.sampled_from(["Plan", "Design"]))
def test_reading_shell_refusal(model, command, stage):
    from logic.workflows import stages

    guarded = stages._reading_shell(lambda command="", **k: "ran", stage)
    result = guarded(command)
    if shell.changes_files(command):
        return  # worded by DR-085's own message (test_differential_slips)
    why = model("readonly_refusal", command=command)
    if why is None:
        assert result == "ran"
    else:
        assert result == model("readonly_message", stage=stage, why=why)


@mirrors("logic.workflows.stages._posix_shell")
@pytest.mark.parametrize("stage", ["Plan", "Design"])
def test_not_posix_refusal(model, monkeypatch, stage):
    from logic.workflows import stages

    monkeypatch.setattr(stages, "_posix_shell", lambda: False)
    guarded = stages._reading_shell(lambda command="", **k: "ran", stage)
    result = guarded("ls")
    tail = result.split("POSIX shells. ", 1)[1]
    assert result == model("readonly_not_posix", stage=stage, after=tail)
    assert model("readonly_runs", posix=False, command="ls") is False
    assert model("readonly_runs", posix=True, command="ls") is True
