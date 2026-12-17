"""Regression tests for the divergences the SmallModels cluster's Lean model found (DR-084).

Each asserts what the Decision Record says. They fail today, so each is a strict xfail: a fix
turns it into an unexpected pass, which fails the suite until the marker is removed. The
matching Lean witness is named in each docstring.
"""

from __future__ import annotations

import io
import json

import pytest

from logic.common.tools.shell import refuse_escaping_command
from logic.common.workspace import Workspace
from logic.errors import MalformedToolCallError, WorkspaceEscapeError
from logic.inference.ollama_chat import OllamaChatModel
from logic.inference.openai_compatible import OpenAICompatibleChatModel
from logic.inference.settings import InferenceSettings

#: Where each finding is reported (an issue, or a private security advisory).
REPORTS: dict[int, str] = {1: 'nitheesh-me/autose#68', 2: 'nitheesh-me/autose#69', 3: 'nitheesh-me/autose#70'}


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, SmallModels-{n} ({REPORTS.get(n, 'not filed')})")


class _Response(io.BytesIO):
    def __enter__(self):
        return self

    def __exit__(self, *exc):
        self.close()
        return False


#: A reply that writes one line over and over: 3,000 characters compressing far below 12%.
_RUNAWAY = ["x1 = check(1)\n"] * 220


def test_rooted_path_with_dots_is_the_workspace_file(tmp_path):
    """DR-084.c1, fixed by nitheesh-me/autose#68 — `AutoSE.SmallModels.rooted_path_used_when_inside`."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    parts = str(root).lstrip("/").split("/")
    written = "/".join(parts[:-1] + ["x", ".."] + parts[-1:] + ["a.py"])
    assert Workspace(root).resolve(written) == root / "a.py"


def test_a_rooted_path_out_of_the_workspace_is_as_before(tmp_path):
    """DR-084.c1 (#68): a rooted path that `..` takes out is still refused; one never inside is relative."""
    root = (tmp_path / "proj").resolve()
    root.mkdir()
    parts = str(root).lstrip("/").split("/")
    with pytest.raises(WorkspaceEscapeError):
        Workspace(root).resolve("/".join(parts + ["..", "other", "a.py"]))
    elsewhere = "/".join(parts[:-1] + ["other", "a.py"])
    assert Workspace(root).resolve(elsewhere) == root.joinpath(*parts[:-1], "other", "a.py")
    assert Workspace(root).resolve("/".join(parts + ["a.py"])) == root / "a.py"


@pytest.mark.parametrize("target", ["inside", "outside"])
def test_a_rooted_path_through_a_link_is_read_collapsed(tmp_path, target):
    """DR-084.c1 (#68): the path used is the one collapsed, whatever `x` links to."""
    base = (tmp_path / "ws").resolve()
    root = base / "proj"
    (root / "sub").mkdir(parents=True)
    (tmp_path / "away").mkdir()
    (base / "x").symlink_to(root / "sub" if target == "inside" else tmp_path / "away")
    parts = str(base).lstrip("/").split("/")
    assert Workspace(root).resolve("/".join(parts + ["x", "..", "proj", "a.py"])) == root / "a.py"


def test_ollama_stops_a_runaway_reply(monkeypatch):
    """DR-084.c2, fixed by nitheesh-me/autose#69 — `AutoSE.SmallModels.every_stream_checks_repetition`."""
    lines = [{"message": {"content": part}, "done": False} for part in _RUNAWAY]
    lines.append({"message": {}, "done": True})
    body = "\n".join(json.dumps(line) for line in lines).encode("utf-8")
    monkeypatch.setattr("urllib.request.urlopen", lambda request, timeout=None: _Response(body))
    settings = InferenceSettings(base_url="http://localhost:11434/v1", model="m",
                                 provider="ollama")
    with pytest.raises(MalformedToolCallError):
        list(OllamaChatModel(settings).stream([{"role": "user", "content": "x"}]))


def test_openai_compatible_stops_the_same_reply(monkeypatch):
    """The control for SmallModels-2: the OpenAI-compatible reader stops it."""
    events = [{"choices": [{"delta": {"content": part}}]} for part in _RUNAWAY]
    body = "".join(f"data: {json.dumps(e)}\n\n" for e in events).encode("utf-8") + b"data: [DONE]\n\n"
    monkeypatch.setattr("urllib.request.urlopen", lambda request, timeout=None: _Response(body))
    settings = InferenceSettings(base_url="http://localhost:8000/v1", model="m", provider="vllm")
    with pytest.raises(MalformedToolCallError):
        list(OpenAICompatibleChatModel(settings).stream([{"role": "user", "content": "x"}]))


def test_a_home_path_is_always_refused(tmp_path, monkeypatch):
    """DR-084.c6, fixed by nitheesh-me/autose#70 (DR amended) —
    `AutoSE.SmallModels.home_path_always_refused`."""
    home = (tmp_path / "home").resolve()
    root = home / "proj"
    root.mkdir(parents=True)
    (root / "notes.txt").write_text("n")
    monkeypatch.setenv("HOME", str(home))
    assert refuse_escaping_command("cat ~/proj/notes.txt", root=root, cwd=root) is not None
    assert refuse_escaping_command("cat ~/other/notes.txt", root=root, cwd=root) is not None
    assert refuse_escaping_command(f"cat {root / 'notes.txt'}", root=root, cwd=root) is None
