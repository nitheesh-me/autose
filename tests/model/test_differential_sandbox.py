"""The Lean model of the sandbox's mount table (`spec/AutoSEModel/Tools/Sandbox.lean`) agrees
with the Python (DR-086).

Hypothesis draws workspaces, home directories and the lists `_policy_inputs` would have chosen,
from a small set of names so that paths overlap often; the Python `mount_table` and
`resolve_mount` and their Lean mirrors (`autose-model`'s `sandbox_*` cases) must agree. A path
is its components after `/` on the Lean side.

What the model does not cover, and the tests in `tests/test_sandbox.py` do: which paths exist
(`_policy_inputs`), the bubblewrap flags each entry becomes (`_flags`), and what the kernel does
with them.
"""

from __future__ import annotations

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common.sandbox import Mount, mount_table, resolve_mount  # noqa: E402

from .conftest import mirrors  # noqa: E402

NAMES = st.sampled_from(["home", "me", "proj", "tmp", "run", ".ssh", ".git", "hooks", "a", "b"])
COMPONENTS = st.lists(NAMES, max_size=4)
PATHS = st.lists(COMPONENTS, max_size=3)


def text(components: list[str]) -> str:
    return "/" + "/".join(components)


def parts(path: str) -> list[str]:
    return [part for part in path.split("/") if part]


def as_json(table: list[Mount]) -> list[dict]:
    return [{"kind": mount.kind, "path": parts(mount.path)} for mount in table]


@mirrors("logic.common.sandbox.mount_table")
@settings(max_examples=300, deadline=None)
@given(
    root=COMPONENTS,
    homes=PATHS,
    tools=PATHS,
    caches=PATHS,
    run_keep=PATHS,
    shown=PATHS,
    pinned=PATHS,
    protected=PATHS,
    hidden=PATHS,
)
def test_mount_table(model, root, homes, tools, caches, run_keep, shown, pinned, protected, hidden):
    python = mount_table(
        text(root),
        homes=[text(p) for p in homes],
        tools=[text(p) for p in tools],
        caches=[text(p) for p in caches],
        run_keep=[text(p) for p in run_keep],
        shown=[text(p) for p in shown],
        pinned=[text(p) for p in pinned],
        protected=[text(p) for p in protected],
        hidden=[text(p) for p in hidden],
    )
    lean = model(
        "sandbox_mount_table",
        root=root,
        homes=homes,
        tools=tools,
        caches=caches,
        run_keep=run_keep,
        shown=shown,
        pinned=pinned,
        protected=protected,
        hidden=hidden,
    )
    assert lean == as_json(python)


KINDS = st.sampled_from(["ro", "rw", "tmpfs", "dev", "proc", "hide", "overlay"])


@mirrors("logic.common.sandbox.resolve_mount")
@settings(max_examples=300, deadline=None)
@given(table=st.lists(st.tuples(KINDS, COMPONENTS), max_size=6), path=COMPONENTS)
def test_resolve_mount(model, table, path):
    mounts = [Mount(kind, text(components)) for kind, components in table]
    python = resolve_mount(mounts, text(path))
    lean = model(
        "sandbox_resolve",
        table=[{"kind": kind, "path": components} for kind, components in table],
        path=path,
    )
    assert lean == (None if python is None else as_json([python])[0])


def test_components_are_compared_whole():
    """`/home/me` is not above `/home/meg`: the Python compares whole components, as the model's
    `isPrefixOf` on component lists does."""
    table = [Mount("ro", "/"), Mount("tmpfs", "/home/me")]
    assert resolve_mount(table, "/home/meg/x") == Mount("ro", "/")
    assert resolve_mount(table, "/home/me/x") == Mount("tmpfs", "/home/me")


# -- DR-086.c6 to c10: when commands run in the sandbox, and who chooses ---------------------
# `spec/AutoSEModel/Tools/SandboxRun.lean`.

import ast  # noqa: E402
import subprocess  # noqa: E402
import tempfile  # noqa: E402
from pathlib import Path  # noqa: E402

import yaml  # noqa: E402
from hypothesis import HealthCheck, example  # noqa: E402

from logic import config as config_module  # noqa: E402
from logic.common import sandbox  # noqa: E402
from logic.common.sandbox import SandboxSettings  # noqa: E402
from logic.common.tool import NothingStarted  # noqa: E402
from logic.common.tools import shell  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402

SRC = Path(__file__).resolve().parents[2] / "src"
FIXTURES = settings(max_examples=150, deadline=None,
                    suppress_health_check=[HealthCheck.function_scoped_fixture])
REASONS = st.one_of(st.none(), st.text(st.characters(blacklist_categories=("Cs",)), max_size=12))


def _probing(why_network, why_no_network):
    """A `_probe` that finds a working bwrap, or none for the given reason, by network setting."""
    def probe(network):
        why = why_network if network else why_no_network
        return ("/usr/bin/bwrap", "") if why is None else (None, why)
    return probe


@mirrors("logic.common.sandbox.status")
@mirrors("logic.common.sandbox.wrap")
@mirrors("logic.common.sandbox.shell")
@mirrors("logic.common.sandbox.refusal")
@mirrors("logic.common.sandbox.notice")
@mirrors("logic.common.tools.shell.run_command")
@FIXTURES
@given(mode=st.sampled_from(sandbox.MODES), network=st.booleans(), why_network=REASONS,
       why_no_network=REASONS, check=st.one_of(st.none(), st.just("Error: refused by the check")))
@example(mode="require", network=True, why_network="bwrap is missing", why_no_network=None,
         check=None)
@example(mode="auto", network=False, why_network=None, why_no_network="no user namespaces",
         check=None)
def test_sandbox_decisions(model, monkeypatch, tmp_path, mode, network, why_network,
                           why_no_network, check):
    """`status`, `wrap`, `refusal`, `notice`, and `run_command`'s order: the shell check (an
    oracle here), the sandbox's refusal, then the command started wrapped or not."""
    monkeypatch.setattr(sandbox, "_probe", _probing(why_network, why_no_network))
    monkeypatch.setattr(sandbox, "_settings", SandboxSettings(mode=mode, network=network))
    monkeypatch.setattr(shell, "refuse_escaping_command", lambda *a, **k: check)
    started: list = []

    def run(argv, **kwargs):
        started.append(argv)
        return subprocess.CompletedProcess(argv, 0, "", "")

    monkeypatch.setattr(shell.subprocess, "run", run)
    result = shell.run_command("echo hi", workspace=Workspace(tmp_path))
    if isinstance(result, NothingStarted):
        assert started == []
        run_json = {"refused": str(result)}
    else:
        assert len(started) == 1
        run_json = {"boxed": isinstance(started[0], list)}
    found = sandbox.status()
    arguments = {"mode": mode, "network": network}
    if why_network is not None:
        arguments["why_network"] = why_network
    if why_no_network is not None:
        arguments["why_no_network"] = why_no_network
    if check is not None:
        arguments["check"] = check
    assert model("sandbox_decide", **arguments) == {
        "active": found.active, "reason": found.reason,
        "wrap": sandbox.wrap(["true"], root=tmp_path) is not None,
        "refusal": sandbox.refusal(), "notice": sandbox.notice(), "run": run_json}


#: A file's `sandbox:` section: absent (`None`), null (`sandbox:` with nothing after it), or a
#: mapping.
SECTIONS = st.one_of(st.none(), st.just("null"), st.fixed_dictionaries(
    {}, optional={"mode": st.sampled_from(sandbox.MODES), "network": st.booleans()}))


def _file(section) -> str:
    if section is None:
        return yaml.safe_dump({})
    return yaml.safe_dump({"sandbox": None if section == "null" else section})


def _section_arguments(key: str, section) -> dict:
    """The `sandbox_choose` argument for a section: left out when absent, JSON null when null."""
    if section is None:
        return {}
    return {key: None if section == "null" else _y(section)}


def _y(section: dict) -> list:
    """A section as the model's `Y`: a list of `[key, leaf]` pairs, in the file's order."""
    return [[key, str(value)] for key, value in section.items()]


@mirrors("logic.config.load_config")
@FIXTURES
@given(found=st.sampled_from(["person", "workspace", "dotautose"]), own=SECTIONS,
       overlay=SECTIONS, workspace_file=st.booleans(), why_network=REASONS,
       why_no_network=REASONS)
@example(found="person", own={"mode": "off"}, overlay={"mode": "off"}, workspace_file=True, why_network=None, why_no_network=None)
@example(found="person", own={"mode": "off", "network": False},
         overlay={"network": False, "mode": "off"}, workspace_file=True, why_network=None, why_no_network=None)
@example(found="person", own={"mode": "require"}, overlay={"mode": "off"}, workspace_file=True, why_network=None, why_no_network=None)
@example(found="workspace", own={"mode": "off"}, overlay=None, workspace_file=True, why_network=None, why_no_network=None)
@example(found="dotautose", own={"mode": "off"}, overlay={"mode": "off"}, workspace_file=True, why_network=None, why_no_network=None)
@example(found="person", own={"mode": "off"}, overlay="null", workspace_file=True, why_network=None, why_no_network=None)
@example(found="person", own="null", overlay="null", workspace_file=True, why_network=None, why_no_network=None)
@example(found="person", own={"mode": "auto"}, overlay=None, workspace_file=False,
         why_network="no bwrap", why_no_network="no bwrap")
def test_load_config_sandbox_section(model, monkeypatch, found, own, overlay, workspace_file,
                                     why_network, why_no_network):
    """Which `sandbox:` section `load_config` sets the sandbox from, and which file's section
    the warnings say is ignored: never a workspace's (DR-086.c7)."""
    monkeypatch.delenv("AUTOSE_SANDBOX", raising=False)
    monkeypatch.delenv("AUTOSE_SANDBOX_NETWORK", raising=False)
    monkeypatch.setattr(sandbox, "_probe", _probing(why_network, why_no_network))
    monkeypatch.setattr(sandbox, "_settings", sandbox._settings)
    with tempfile.TemporaryDirectory() as scratch:
        base = Path(scratch)
        root = base / "ws"
        (root / ".autose").mkdir(parents=True)
        ws_file = root / ".autose" / "config.yaml"
        if found == "workspace":
            path, workspace_file = ws_file, True
        elif found == "dotautose":
            (base / "other" / ".autose").mkdir(parents=True)
            path = base / "other" / ".autose" / "config.yaml"
        else:
            path = base / "config.yaml"
        path.write_text(_file(own))
        if workspace_file and found != "workspace":
            ws_file.write_text(_file(overlay))
        loaded = config_module.load_config(path, workspace_root=root)
        want = model("sandbox_choose", in_workspace=found != "person", exists=workspace_file,
                     same=found == "workspace", **_section_arguments("own", own),
                     **({} if found == "workspace" else _section_arguments("overlay", overlay)))
        assert loaded.sandbox == config_module._sandbox_settings(
            own if want["used"] and own != "null" else {})
        ignored = [w for w in loaded.warnings if w.startswith("The sandbox section in ")]
        assert ignored == {
            "": [],
            "found": [f"The sandbox section in {path} is ignored: only your own config file "
                      "can change the sandbox."],
            "workspace": [f"The sandbox section in {ws_file} is ignored: only your own config "
                          "file can change the sandbox."],
        }[want["ignored"]]
        # The start-up notice is said once (DR-086.c8).
        told = sandbox.notice(loaded.sandbox)
        assert loaded.warnings.count(told) == (0 if told is None else 1)


def _with_platform(node: ast.AST, windows: bool = False):
    """Every node below *node*, with whether it sits under `if sys.platform == "win32":`."""
    for child in ast.iter_child_nodes(node):
        if isinstance(child, ast.If) and ast.unparse(child.test) == "sys.platform == 'win32'":
            for part in child.body:
                yield part, True
                yield from _with_platform(part, True)
            for part in child.orelse:
                yield part, windows
                yield from _with_platform(part, windows)
        else:
            yield child, windows
            yield from _with_platform(child, windows)


def _assigned_from(fn: ast.AST, name: str) -> list[str]:
    """Every value assigned to *name* in *fn*."""
    return [ast.unparse(n.value) for n in ast.walk(fn)
            if isinstance(n, (ast.Assign, ast.AnnAssign, ast.AugAssign)) and n.value is not None
            and any(ast.unparse(t) == name
                    for t in (n.targets if isinstance(n, ast.Assign) else [n.target]))]


def _sandbox_facts() -> dict:
    """From the source: each child a call starts and how it forms its argv; each
    `ProcessManager.start` call and whether it hands over the sandbox's argv; each
    `start_in_background` call and whether it passes the root."""
    from tests.model.test_differential_tools import _functions

    boxes, starts, calls = [], [], []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        tree = ast.parse(path.read_text(encoding="utf-8"))
        for qualname, fn in _functions(tree, module):
            for node, windows in _with_platform(fn):
                if not isinstance(node, ast.Call):
                    continue
                func = ast.unparse(node.func)
                if func in ("subprocess.run", "subprocess.Popen"):
                    first = node.args[0]
                    boxed = "plain"
                    if ast.unparse(first) == "self._argv or self.command":
                        boxed = "caller_argv"
                    elif isinstance(first, ast.BoolOp) and isinstance(first.op, ast.Or) and \
                            isinstance(first.values[0], ast.Name):
                        sources = _assigned_from(fn, first.values[0].id)
                        if sources and all(source.startswith(("sandbox.shell(", "sandbox.wrap("))
                                           for source in sources):
                            boxed = "wrapped"
                    boxes.append({"function": qualname, "call": func, "boxed": boxed,
                                  "windows": windows})
                elif func.endswith("processes.start"):
                    argv = next((k.value for k in node.keywords if k.arg == "argv"), None)
                    starts.append({"function": qualname, "sandbox_argv": isinstance(argv, ast.Name)
                                   and all("sandbox.shell(" in value
                                           for value in _assigned_from(fn, argv.id))})
                elif func == "start_in_background":
                    calls.append({"function": qualname,
                                  "passes_root": any(k.arg == "root" for k in node.keywords)})
    order = lambda s: (s["function"], s.get("call", ""), s.get("windows", False))  # noqa: E731
    return {"box_sites": sorted(boxes, key=order), "starts": sorted(starts, key=order),
            "background_calls": sorted(calls, key=order), "guards": _guards(),
            "callers": _callers()}


#: Calls that lead to a wrapped start.
_LEADS_TO_START = ("sandbox.shell", "sandbox.wrap", "start_in_background", "_invoke")


def _guards() -> list[dict]:
    """For each function that calls `sandbox.refusal()`: whether it assigns it to a name, returns
    from an `if <name>:` right after, and calls nothing that leads to a start before that."""
    from tests.model.test_differential_tools import _functions

    found = []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        for qualname, fn in _functions(ast.parse(path.read_text(encoding="utf-8")), module):
            asked = [n for n in ast.walk(fn) if isinstance(n, ast.Assign)
                     and ast.unparse(n.value) == "sandbox.refusal()"]
            if not asked or qualname.startswith("logic.common.sandbox."):
                continue
            name = ast.unparse(asked[0].targets[0])
            checks = [n for n in ast.walk(fn) if isinstance(n, ast.If)
                      and ast.unparse(n.test) == name and isinstance(n.body[-1], ast.Return)]
            starts = [n.lineno for n in ast.walk(fn) if isinstance(n, ast.Call)
                      and ast.unparse(n.func) in _LEADS_TO_START]
            first = len(asked) == 1 and len(checks) == 1 and \
                checks[0].lineno == asked[0].end_lineno + 1 and \
                all(line > checks[0].end_lineno for line in starts)
            found.append({"function": qualname, "refuses_first": first})
    return sorted(found, key=lambda g: g["function"])


def _callers() -> list[list[str]]:
    """Who calls `_invoke` (by name) and `launch` (as a method)."""
    from tests.model.test_differential_tools import _functions

    found = []
    for path in sorted(SRC.rglob("*.py")):
        module = ".".join(path.relative_to(SRC).with_suffix("").parts)
        for qualname, fn in _functions(ast.parse(path.read_text(encoding="utf-8")), module):
            for node in ast.walk(fn):
                if isinstance(node, ast.Call):
                    func = ast.unparse(node.func)
                    if func == "_invoke":
                        found.append(["logic.common.repository._invoke", qualname])
                    elif func.endswith(".launch"):
                        found.append(["logic.common.processes.BackgroundProcess.launch", qualname])
    return sorted(map(list, {tuple(pair) for pair in found}))


@mirrors("logic.common.tools.shell.run_command")
@mirrors("logic.common.processes.BackgroundProcess.launch")
@mirrors("logic.automation.run_watch_command")
@mirrors("logic.common.repository._invoke")
@mirrors("logic.common.tools.background.start_in_background")
@mirrors("gui.bridge.SessionBridge._start_for_person")
@mirrors("logic.common.repository.run_git")
def test_sandbox_sites(model):
    """DR-086.c6's and c9's tables (`boxSites`, `starts`, `backgroundCalls`, `guards`,
    `callers`) are what the source holds."""
    facts = model("tools_facts")
    order = lambda s: (s["function"], s.get("call", ""), s.get("windows", False))  # noqa: E731
    want = {key: sorted(facts[key], key=order)
            for key in ("box_sites", "starts", "background_calls", "guards")}
    want["callers"] = sorted(facts["callers"])
    assert _sandbox_facts() == want
