"""Differential tests for `logic.common.browse` (the Files view, DR-051) against
`AutoSE.Dashboard.Facts`: the listing and reading of a real workspace."""

from __future__ import annotations

import os
from pathlib import Path

import pytest

from logic.common.browse import (
    MAX_SHOWN_BYTES,
    SKIP_DIRECTORIES,
    list_workspace,
    read_workspace_file,
)
from logic.common.workspace import Workspace
from logic.errors import WorkspaceEscapeError
from tests.model.conftest import mirrors

FILES = {
    "a.txt": b"hello\n",
    "sub/b.bin": b"ab\x00cd",
    "sub/deeper/c.py": "print('é')\n".encode(),
    ".git/config": b"[core]\n",
    "node_modules/x/index.js": b"x",
    "big.log": b"z" * (MAX_SHOWN_BYTES + 10),
    "bad.txt": b"\xff\xfe ok",
}


@pytest.fixture
def tree(tmp_path):
    root = tmp_path / "ws"
    for name, data in FILES.items():
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    outside = tmp_path / "secret.txt"
    outside.write_text("s", encoding="utf-8")
    (root / "out.txt").symlink_to(outside)
    (root / "dangling.txt").symlink_to(root / "gone")
    (root / "dir").mkdir()
    return root


def _walked(root: Path, workspace: Workspace) -> list[dict]:
    """Every file an unpruned walk meets, in `list_workspace`'s order."""
    files = []
    for directory, dirnames, filenames in os.walk(root):
        dirnames.sort()
        for name in sorted(filenames):
            path = Path(directory) / name
            inside = workspace.contains(path)
            try:
                path.stat()
                stats = True
            except OSError:
                stats = False
            files.append({"parts": list(path.relative_to(root).parts), "inside": inside, "stats": stats})
    return files


@mirrors("logic.common.browse.list_workspace")
@mirrors("logic.common.browse.MAX_SHOWN_BYTES")
def test_list_workspace(model, tree, monkeypatch):
    workspace = Workspace(tree)
    walked = _walked(tree, workspace)
    for cap in (5000, 3):
        monkeypatch.setattr("logic.common.browse.MAX_LISTED", cap)
        files, stopped = list_workspace(workspace)
        lean = model("browse_list", files=walked)
        if cap == 5000:
            assert lean == {"paths": [f["path"] for f in files], "stopped": stopped}
        else:  # the model's cap is 5000: compare the first `cap` and that more were found
            assert lean["paths"][:cap] == [f["path"] for f in files] and stopped
    assert not any(part in SKIP_DIRECTORIES for f in files for part in f["path"].split("/")[:-1])


@mirrors("logic.common.browse.read_workspace_file")
@mirrors("logic.common.browse.FileText.to_dict")
@pytest.mark.parametrize("path", ["a.txt", "sub/b.bin", "sub/deeper/c.py", ".git/config",
                                  "big.log", "bad.txt", "dir", "missing.txt", "../secret.txt",
                                  "out.txt"])
def test_read_workspace_file(model, tree, path):
    workspace = Workspace(tree)
    try:
        resolved = workspace.resolve(path)
        parts = list(resolved.relative_to(workspace.root).parts)
        is_file = resolved.is_file()
    except WorkspaceEscapeError:
        parts, is_file = None, False
    data = list((tree / path).read_bytes()[:MAX_SHOWN_BYTES]) if is_file else []
    size = (tree / path).stat().st_size if is_file else 0
    lean = model("browse_read", parts=parts, is_file=is_file, size=size, data=data)
    try:
        shown = read_workspace_file(workspace, path)
    except WorkspaceEscapeError:
        assert lean == {"status": 403}
        return
    except PermissionError:
        assert lean == {"status": 403}
        return
    except FileNotFoundError:
        assert lean == {"status": 404}
        return
    record = shown.to_dict()
    assert list(record) == model("browse_file_text_keys")
    assert lean["status"] == 200 and lean["path"] == record["path"]
    assert lean["binary"] == record["binary"] and lean["truncated"] == record["truncated"]
    expected = "" if lean["binary"] else bytes(lean["text"]).decode("utf-8", errors="replace")
    assert expected == record["text"]
