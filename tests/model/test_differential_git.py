"""Differential tests for `logic.common.repository`'s steps against `AutoSE.Tools.GitGuard`
(DR-025, amended): the arguments `_harden` builds, the bare layout `_bare_at` refuses, what is
read from git's config listing, the files `_workspace_config` refuses, the git `_git_program`
picks, the environments, `_invoke`'s answers, and the order `run_git` refuses in."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path
from unittest import mock

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common import repository  # noqa: E402
from tests.model.conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=150, deadline=None)
WORDS = st.sampled_from(["status", "diff", "log", "show", "rev-parse", "--porcelain", "-n", "5",
                         "--", ".", "--literal-pathspecs", "config", "-z"])


@mirrors("logic.common.repository._harden")
@SETTINGS
@given(args=st.lists(WORDS, max_size=5))
def test_harden(model, args):
    assert model("git_harden", args=args) == repository._harden(args)


@mirrors("logic.common.repository._bare_at")
@SETTINGS
@given(entries=st.sets(st.sampled_from([".git", "HEAD", "refs", "commondir", "objects", "x"])))
def test_bare_at(model, tmp_path_factory, entries):
    root = tmp_path_factory.mktemp("top")
    for name in entries:
        (root / name).mkdir()
    assert model("git_bare_at", entries=sorted(entries)) == repository._bare_at(root)


ORIGINS = st.sampled_from(["file:.git/config", "file:/etc/gitconfig", "command line:",
                           "file:notes/inc.cfg", "blob:abc"])
KEYS = st.sampled_from(["core.bare", "filter.lfs.clean", "filter.lfs.smudge", "filter.a.b.clean",
                        "filter.x", "filter.a=b.clean", "include.path", "filter..clean"])


@mirrors("logic.common.repository._config_files")
@mirrors("logic.common.repository._filter_names")
@mirrors("logic.common.repository._filter_pins")
@SETTINGS
@given(entries=st.lists(st.tuples(ORIGINS, KEYS, st.sampled_from(["", "v", "a\nb"])), max_size=5),
       trailing=st.booleans())
def test_config_listing(model, entries, trailing):
    listing = "\0".join(f"{origin}\0{key}\n{value}" for origin, key, value in entries)
    if trailing and listing:
        listing += "\0"
    assert model("git_listing", listing=listing) == {
        "files": repository._config_files(listing),
        "names": repository._filter_names(listing),
        "pins": repository._filter_pins(listing),
    }


@mirrors("logic.common.repository._inside")
@SETTINGS
@given(path=st.lists(st.sampled_from(["a", "b", ".git"]), max_size=3),
       root=st.lists(st.sampled_from(["a", "b"]), max_size=2))
def test_inside(model, path, root):
    base = Path("/w")
    assert model("git_inside", path=path, root=root) == \
        repository._inside(base.joinpath(*path), base.joinpath(*root))


NAMES = st.sampled_from([".git/config", "notes/inc.cfg", ".git/../notes/x", "../outside.cfg",
                         "sub/.git/config", "a.cfg"])


@mirrors("logic.common.repository._workspace_config")
@SETTINGS
@given(names=st.lists(NAMES, max_size=4))
def test_workspace_config(model, tmp_path_factory, names):
    base = tmp_path_factory.mktemp("ws")
    root = base / "root"
    root.mkdir()
    real = Path(os.path.realpath(root))
    files = []
    for name in names:
        path = Path(os.path.realpath(root / name))
        files.append(list(path.relative_to(real).parts) if repository._inside(path, real) else None)
    assert model("git_workspace_config", files=files) == repository._workspace_config(root, names)


@mirrors("logic.common.repository._git_program")
@mirrors("logic.common.repository._outside_path")
@SETTINGS
@given(layout=st.lists(st.sampled_from(["none", "outside", "inside", "relative"]), max_size=4))
def test_git_program(model, tmp_path_factory, layout):
    base = tmp_path_factory.mktemp("path")
    root = base / "ws"
    root.mkdir()
    entries, folders = [], []
    for k, kind in enumerate(layout):
        folder = (root if kind == "inside" else base) / f"bin{k}"
        folder.mkdir()
        if kind != "none":
            git = folder / "git"
            git.write_text("#!/bin/sh\n", encoding="utf-8")
            git.chmod(0o755)
        if kind == "relative":
            folders.append(f"bin{k}")
            continue
        folders.append(str(folder))
        entries.append({"entry": str(folder), "inside": None if kind == "none" else kind == "inside"})
    # The model is given the entries `_outside_path` keeps, each with its git.
    kept = repository._outside_path(os.pathsep.join(folders), Path(os.path.realpath(root)))
    lean_entries = [e for e in entries if e["entry"] in kept]
    with mock.patch.dict(os.environ, {"PATH": os.pathsep.join(folders)}, clear=True):
        found = repository._git_program(root)
    expected = model("git_program", entries=[{k: v for k, v in e.items() if v is not None}
                                             for e in lean_entries])
    assert expected == (str(Path(found).parent) if found else None)


ENVS = st.dictionaries(st.sampled_from(["PATH", "HOME", "GIT_CONFIG_NOSYSTEM", "AUTOSE_X", "LANG",
                                        "GIT_TRACE2"]), st.sampled_from(["1", "/usr/bin", ""]),
                       max_size=5)


@mirrors("logic.common.repository._reading_environment")
@SETTINGS
@given(env=ENVS)
def test_reading_environment(model, env):
    with mock.patch.dict(os.environ, env, clear=True):
        got = repository._reading_environment()
    assert dict(model("git_reading_env", env=[[k, v] for k, v in env.items()])) == got


@mirrors("logic.common.repository._invoke")
@pytest.mark.parametrize("outcome", ["not_found", "timeout", "os_error", "ok", "fail_quiet",
                                     "fail_said"])
def test_invoke(model, tmp_path, outcome):
    def run(argv, **kwargs):
        if outcome == "not_found":
            raise FileNotFoundError(argv[0])
        if outcome == "timeout":
            raise subprocess.TimeoutExpired(argv, 30)
        if outcome == "os_error":
            raise OSError("no such device")
        code, err = {"ok": (0, ""), "fail_quiet": (128, " \x0c\x0b\n"), "fail_said": (1, " bad \n")}[outcome]
        return subprocess.CompletedProcess(argv, code, stdout="out", stderr=err)

    with mock.patch.object(repository.sandbox, "wrap", lambda argv, root: None), \
            mock.patch.object(repository.subprocess, "run", run):
        got = repository._invoke(tmp_path, ["git", "status"], {})
    args = {"kind": outcome}
    if outcome == "os_error":
        args["message"] = "no such device"
    if outcome in ("ok", "fail_quiet", "fail_said"):
        code, err = {"ok": (0, ""), "fail_quiet": (128, " \x0c\x0b\n"), "fail_said": (1, " bad \n")}[outcome]
        args.update(kind="exited", code=code, out="out", err=err)
    assert model("git_invoke", **args) == list(got)


@mirrors("logic.common.repository.run_git")
@pytest.mark.parametrize("stop", ["unconfined", "bare", "no_git", "listing", "written", "filter_eq",
                                  "runs"])
def test_run_git_refusals(model, tmp_path, stop):
    """Each check `run_git` makes before the subcommand, and that it runs when none stops it."""
    listing = "file:.git/config\0core.bare\nfalse"
    if stop == "written":
        listing = "file:notes/inc.cfg\0include.path\nx"
    if stop == "filter_eq":
        listing = "file:.git/config\0filter.a=b.clean\nx"
    calls = []

    def invoke(root, argv, environment):
        calls.append(argv)
        if "--list" in argv:
            return (stop != "listing", listing if stop != "listing" else "fatal: bad config")
        return (True, "ran")

    (tmp_path / "notes").mkdir()
    (tmp_path / "notes" / "inc.cfg").write_text("", encoding="utf-8")
    with mock.patch.object(repository.sandbox, "refusal",
                           lambda: "no sandbox" if stop == "unconfined" else None), \
            mock.patch.object(repository, "_bare_at", lambda root: stop == "bare"), \
            mock.patch.object(repository, "_git_program", lambda root: None if stop == "no_git" else "git"), \
            mock.patch.object(repository, "_carried", lambda root, git: []), \
            mock.patch.object(repository, "_invoke", invoke):
        got = repository.run_git(tmp_path, "status")
    files = repository._config_files(listing)
    written = repository._workspace_config(tmp_path, files) if stop not in ("listing",) else None
    args = {"unconfined": "no sandbox" if stop == "unconfined" else "", "bare": stop == "bare",
            "git_found": stop != "no_git", "listing_ok": stop != "listing",
            "listing": "fatal: bad config" if stop == "listing" else listing,
            "filters": repository._filter_names(listing)}
    if written:
        args["written"] = written
    refusal = model("git_refusal", **args)
    if refusal is None:
        assert got == (True, "ran")
    else:
        assert got == (False, refusal)


@mirrors("logic.common.repository._carried")
@pytest.mark.skipif(shutil.which("git") is None, reason="needs git")
@pytest.mark.parametrize("system", [None, False, True])
@pytest.mark.parametrize("global_var", [False, True])
@pytest.mark.parametrize("home_inside", [False, True, None])
def test_carried(model, tmp_path, system, global_var, home_inside):
    """Only `safe.directory` is carried from the person's own config files (the system one, and
    the global ones: `GIT_CONFIG_GLOBAL`'s, or under `XDG_CONFIG_HOME` and `HOME`), none from a
    file in the workspace, with a leading `~` expanded. `None`: that file does not exist."""
    root = tmp_path / "ws"
    root.mkdir()
    outside = tmp_path / "out"
    outside.mkdir()
    home = (root if home_inside else outside) / "home"
    home.mkdir()
    env = {"HOME": str(home), "XDG_CONFIG_HOME": str(outside / "xdg"),
           "PATH": os.environ.get("PATH", "")}
    files = []
    if system is None:
        env["GIT_CONFIG_NOSYSTEM"] = "1"
    else:
        path = (root if system else outside) / "system.cfg"
        path.write_text("[safe]\n\tdirectory = /s\n", encoding="utf-8")
        env["GIT_CONFIG_SYSTEM"] = str(path)
        files.append({"inside": system, "values": ["/s"]})
    if global_var:
        path = outside / "global.cfg"
        path.write_text("[safe]\n\tdirectory = ~/g\n\tdirectory = ~\n", encoding="utf-8")
        env["GIT_CONFIG_GLOBAL"] = str(path)
        files.append({"inside": False, "values": ["~/g", "~"]})
    elif home_inside is not None:
        (home / ".gitconfig").write_text("[safe]\n\tdirectory = /h1\n\tdirectory = /h2\n",
                                         encoding="utf-8")
        files.append({"inside": home_inside, "values": ["/h1", "/h2"]})
    repository._read_carried.cache_clear()
    real_stat = os.stat
    seen: dict[str, int] = {}

    def stat(path, *args, **kwargs):
        # A file's stamp (its second look, after `is_file`) cannot be read: the stamp only
        # names the cache entry, so nothing changes.
        seen[str(path)] = seen.get(str(path), 0) + 1
        if seen[str(path)] == 2 and str(path).endswith((".cfg", ".gitconfig")):
            raise OSError("gone")
        return real_stat(path, *args, **kwargs)

    with mock.patch.dict(os.environ, env, clear=True), mock.patch.object(repository.os, "stat", stat):
        got = repository._carried(root, shutil.which("git"))
    assert model("git_carried", home=str(home), files=files) == got


@mirrors("logic.common.repository._read_carried")
@SETTINGS
@given(outs=st.lists(st.one_of(
    st.sampled_from(["os_error", "timeout", "exit_1"]),
    st.lists(st.tuples(st.sampled_from(["file:/a", "file:/b c", "command line:", "blob:x"]),
                       st.sampled_from(["/p", "~", ""])), max_size=3)), max_size=3))
def test_read_carried(model, outs):
    runs = iter(outs)

    def run(argv, **kwargs):
        out = next(runs)
        if out == "os_error":
            raise OSError("no git")
        if out == "timeout":
            raise subprocess.TimeoutExpired(argv, 30)
        if out == "exit_1":
            return subprocess.CompletedProcess(argv, 1, stdout="", stderr="")
        stdout = "".join(f"{origin}\0{value}\0" for origin, value in out)
        return subprocess.CompletedProcess(argv, 0, stdout=stdout, stderr="")

    sources = tuple(("--file", f"/f{k}") for k in range(len(outs)))
    repository._read_carried.cache_clear()
    with mock.patch.object(repository.subprocess, "run", run):
        got = repository._read_carried("git", sources, tuple(None for _ in sources))
    lean = model("git_read_carried", outs=[None if isinstance(o, str) else [list(p) for p in o]
                                           for o in outs])
    assert [tuple(p) for p in lean] == list(got)


@mirrors("logic.common.repository._bare_at")
def test_bare_at_unreadable(model, tmp_path):
    """A top folder that cannot be looked at is refused as if it were bare."""
    with mock.patch.object(repository.os.path, "lexists", side_effect=OSError("denied")):
        got = repository._bare_at(tmp_path)
    assert model("git_bare_checked", unreadable=True, entries=[]) == got
