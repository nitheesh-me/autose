"""The Lean model of the approval gate (`spec/AutoSEModel/Approval/`) against the Python.

Pure mirrors get a Hypothesis test each. The bridge's state machine (`Approval/Bridge.lean`)
has no differential test: its operations run on HTTP and worker threads around a live
session, which a pure test cannot drive; its refutation is reproduced directly in
`test_findings_approval.py`. The fact tables (`Approval/Facts.lean`) are recomputed here from
the source with `ast` and compared with the tables the model exports.
"""

from __future__ import annotations

import ast
import io
import tempfile
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402
from rich.console import Console  # noqa: E402

from logic.common.allowances import (  # noqa: E402
    _BEFORE_PAREN,
    _DOUBLED,
    _EXPANDS,
    Allowance,
    _contexts,
    _once_reason,
    allowance_for_rule,
    normalise,
    offer_for,
    standing_for,
)
from logic.common.approval import (  # noqa: E402
    ApprovalDecision,
    ApprovalPolicy,
    ApprovalRequest,
    denial_result,
)
from logic.common.events import Event, RecordingEventSink  # noqa: E402
from logic.common.execution import ToolExecutor  # noqa: E402
from logic.common.processes import background_form  # noqa: E402
from logic.common.tool import Tool  # noqa: E402
from logic.common.workspace import Workspace  # noqa: E402
from logic.inference.types import ToolCall  # noqa: E402
from logic.saved_allowances import recheck_rule  # noqa: E402
from tui.approval import TerminalApprovalGate  # noqa: E402

from .conftest import mirrors  # noqa: E402

SETTINGS = settings(max_examples=600, deadline=None)
SRC = Path(__file__).resolve().parents[2] / "src"

#: Pieces commands are made of: words, every character the shell expands (outside quotes and
#: inside double quotes), quotes, comments, blanks of every kind and newlines, so the generated
#: strings hit every branch of the reading of quotes, the expansion check and `normalise`.
TOKENS = [
    "git", "status", "pytest", "-q", "rm", "-rf", ".", "cd", "app", "&&", "||", ";", "|",
    "tail", "x", "2>&1", ">", "<", "&", "'", '"', "\\", "$", "$(", "${", "$HOME", "$'", "`",
    "(", ")", "*", "?", "[", "]", "{", "}", "{a,b}", "~", "!", "<(", ">(", "@(", "+(", "@", "+",
    "#", "a#b", "# c", "\n", "\r", "\t", " ", "  ", "nohup", "npm", "run", "dev", "'a  b'",
    '"q  r"', '"$x"', "'$x'", "=", "a=b", "^", "%", ",", "é", "<<", "<<EOF", "<<'EOF'", "EOF",
    "((", "))", "(( 0 #", "it's",
]
COMMANDS = st.lists(
    st.tuples(st.sampled_from(TOKENS), st.sampled_from(["", " ", " ", "  ", "\t"])), min_size=1,
    max_size=9,
).map(lambda items: "".join(token + gap for token, gap in items))


@mirrors("logic.common.allowances._contexts")
@SETTINGS
@given(command=COMMANDS)
def test_contexts(model, command):
    contexts, still_open = _contexts(command)
    assert model("approval_contexts", command=command) == {
        "contexts": contexts, "open": bool(still_open)}


@mirrors("logic.common.allowances._once_reason")
@SETTINGS
@given(command=COMMANDS)
def test_once_reason(model, command):
    lean = model("approval_once_reason", command=command)
    if lean is None:
        expected = ""
    elif lean["kind"] == "unclosed":
        expected = "a quote in it is not closed"
    else:
        table = {"expands": _EXPANDS, "paren": _BEFORE_PAREN, "doubled": _DOUBLED}[lean["kind"]]
        what = table[lean["char"]]
        expected = (f"it expands {what}, whose result is not in the command's text "
                    "and can change from one run to the next")
    assert _once_reason(command) == expected


@mirrors("logic.common.allowances.normalise")
@SETTINGS
@given(command=COMMANDS)
def test_normalise(model, command):
    assert model("approval_normalise", command=command) == normalise(command)


@mirrors("logic.common.processes.background_form")
@SETTINGS
@given(command=COMMANDS)
def test_background_form(model, command):
    assert model("approval_background_form", command=command) == background_form(command)


#: `cwd` as a model sends it: absent, the default, or another directory.
CWDS = st.sampled_from([None, "", ".", "build", "./", " .", ".."])


def _run(command: str, cwd: str | None) -> dict:
    return {"command": command} if cwd is None else {"command": command, "cwd": cwd}


@mirrors("logic.common.allowances.offer_for")
@mirrors("logic.common.allowances._offer")
@mirrors("logic.common.allowances.AllowanceOffer.every")
@mirrors("logic.common.allowances._default_cwd")
@SETTINGS
@given(command=COMMANDS, cwd=CWDS, confined=st.booleans())
def test_offer_for(model, command, cwd, confined):
    """With and without a sandbox (`commands_confined()`, GHSA-29vr-ww96-qrqg)."""
    offer = offer_for(ApprovalRequest("run_command", _run(command, cwd)), confined=confined)
    expected = [item.pattern for item in offer.every] or None
    assert model("approval_offer_for", **_run(command, cwd), confined=confined) == expected


@mirrors("logic.common.allowances.allowance_for_rule")
@SETTINGS
@given(pattern=COMMANDS)
def test_allowance_for_rule(model, pattern):
    try:
        expected = allowance_for_rule("run_command", pattern).pattern
    except ValueError:
        expected = None
    assert model("approval_allowance_for_rule", pattern=pattern) == expected


@mirrors("logic.saved_allowances.recheck_rule")
@mirrors("logic.saved_allowances._recheck_all")
@SETTINGS
@given(
    tool=st.sampled_from(["run_command", "web_search", "write_file", "edit_file", "read_file", "x"]),
    pattern=st.one_of(COMMANDS, st.just("")),
)
def test_recheck_rule(model, tool, pattern):
    try:
        found = recheck_rule(tool, pattern)
        expected = {"tool": found.tool, "pattern": found.pattern}
    except ValueError:
        expected = None
    assert model("approval_recheck_rule", tool=tool, pattern=pattern) == expected


@mirrors("logic.common.allowances.standing_for")
@mirrors("logic.common.allowances.Allowance.covers")
@SETTINGS
@given(command=COMMANDS, cwd=CWDS, allowed=st.lists(st.one_of(COMMANDS, st.sampled_from(
    ["pytest", "git status", "cd", "pytest -q", "x", "rm -rf ."])), max_size=4),
    confined=st.booleans())
def test_standing_for(model, command, cwd, allowed, confined):
    # Half the time, also hold the command's own text, so both answers are drawn.
    offered = offer_for(ApprovalRequest("run_command", {"command": command}), confined=True).allowance
    if offered is not None and len(allowed) % 2:
        allowed = [*allowed, offered.pattern]
    request = ApprovalRequest("run_command", _run(command, cwd))
    held = [Allowance("run_command", item) for item in allowed]
    found = standing_for(request, held, confined=confined)
    expected = found.pattern if found is not None else None
    assert model(
        "approval_standing_for", **_run(command, cwd), allowed=allowed, confined=confined
    ) == expected
    if found is not None:
        assert found.covers(request, confined=confined)
    if not confined:
        assert found is None


ARG_VALUES = st.one_of(st.none(), st.integers(), st.sampled_from(["", " ", "  ls -la ", "https://x.org/a", "q"]))
ARGS = st.dictionaries(
    st.sampled_from(["command", "url", "query", "path", "cwd", "workspace", "processes"]),
    ARG_VALUES, max_size=4,
)


def _args(args: dict) -> list:
    return [[key, value if isinstance(value, str) else None] for key, value in args.items()]


@mirrors("logic.common.approval.ApprovalRequest.summary")
@SETTINGS
@given(args=ARGS)
def test_summary(model, args):
    summary = ApprovalRequest("run_command", args).summary
    lean = model("approval_summary", args=_args(args))
    if lean is None:  # the JSON dump of every argument
        assert all(not (isinstance(args.get(k), str) and args[k].strip())
                   for k in ("command", "url", "query", "path"))
    else:
        assert lean == summary


@mirrors("logic.common.approval.denial_result")
@SETTINGS
@given(reason=st.sampled_from(["", "  ", "use rg", " no thanks. "]),
       command=st.sampled_from(["ls", "rm -rf ."]))
def test_denial_result(model, reason, command):
    request = ApprovalRequest("run_command", {"command": command})
    expected = denial_result(request, ApprovalDecision.deny(reason))
    assert model("approval_denial_result", tool="run_command", summary=request.summary,
                 reason=reason) == expected


_WORKSPACE = Workspace.at(tempfile.mkdtemp(prefix="autose-approval-model-"))

GATES = st.one_of(
    st.just({"kind": "none"}),
    st.builds(lambda ok, reason: {"kind": "decides", "approved": ok, "reason": reason},
              st.booleans(), st.sampled_from(["", "fine", "not now"])),
    st.builds(lambda m: {"kind": "raises", "message": m}, st.sampled_from(["boom", "closed"])),
)


class _Gate:
    def __init__(self, spec: dict) -> None:
        self.spec = spec

    def request(self, request):
        if self.spec["kind"] == "raises":
            raise RuntimeError(self.spec["message"])
        return ApprovalDecision(self.spec["approved"], self.spec["reason"])


@mirrors("logic.common.execution.ToolExecutor.execute")
@mirrors("logic.common.execution.ToolExecutor._resolve_approval")
@mirrors("logic.common.execution.ToolExecutor.__init__")
@mirrors("logic.common.approval.ApprovalPolicy.resolve")
@mirrors("logic.common.approval.ApprovalPolicy.requires")
@SETTINGS
@given(
    name=st.sampled_from(["run_command", "web_search", "fetch_url", "write_file", "read_file", "nope"]),
    args=ARGS, gate=GATES, require_edit=st.booleans(), parse_error=st.booleans(),
    schema=st.lists(st.sampled_from(["command", "url", "query", "path", "cwd"]), unique=True),
)
def test_execute(model, name, args, gate, require_edit, parse_error, schema):
    ran: list[str] = []
    registered = ["run_command", "web_search", "fetch_url", "write_file", "read_file"]

    def handler(**kwargs):
        ran.append("handler")
        # Recorded where it runs: between `tool_called` and `tool_completed`, when it runs.
        sink.events.append(Event(type="handler", message="", data={}))
        return "ok"

    tools = {n: Tool(n, "", {k: {"type": "string"} for k in schema}, [], handler)
             for n in registered}
    sink = RecordingEventSink()
    executor = ToolExecutor(
        tools, workspace=_WORKSPACE,
        approval_gate=None if gate["kind"] == "none" else _Gate(gate),
        approval_policy=ApprovalPolicy.resolve(require_edit_approval=require_edit),
        events=sink,
    )
    call = ToolCall(id="c1", name=name, arguments=dict(args),
                    parse_error="bad json" if parse_error else "")
    result = executor.execute(call)
    events = []
    for event in sink.events:
        if event.type == "approval_resolved":
            events.append(["approval_resolved", event.data["approved"], event.data["reason"]])
        elif event.type in ("approval_requested", "tool_called", "handler", "tool_completed"):
            events.append([event.type])
    lean = model("approval_execute", name=name, args=_args(args), tools=registered,
                 parse_error=parse_error, require_edit=require_edit, gate=gate, schema=schema)
    assert lean["executed"] == result.executed
    assert bool(ran) == (["handler"] in events)
    assert lean["approved"] == result.approved
    assert lean["events"] == events
    # The executor's own answers are compared word for word (a denial's summary aside); the
    # model's "unknown" and "parse" stand for messages other tests pin.
    if lean["denial"] is not None and "{…}" not in lean["denial"] \
            and lean["denial"] not in ("unknown", "parse"):
        assert lean["denial"] == result.content


@mirrors("tui.approval.TerminalApprovalGate._decide")
@SETTINGS
@given(command=COMMANDS, answer=st.sampled_from(
    ["", " ", "y", "YES", "ok.", "a", "Always!", "all", "n", "No", "stop", "use rg instead", "a b"]))
def test_tui_decide(model, command, answer):
    out = io.StringIO()
    gate = TerminalApprovalGate(Console(file=out, width=200))
    decision = gate._decide(ApprovalRequest("run_command", {"command": command}), answer)
    lean = model("approval_tui_decide", command=command, answer=answer)
    assert lean["approved"] == decision.approved
    if not decision.reason.startswith("the user allowed"):
        assert lean["reason"] == decision.reason
    assert lean["always"] == [item.pattern for item in gate._always_allow.values()]
    assert lean["note"] == ("running it once" in out.getvalue())


# -- fact tables --------------------------------------------------------------

GATED = {"run_command", "web_search", "fetch_url"}
EDIT_GATED = {"write_file", "edit_file"}


def _module(path: Path) -> str:
    return ".".join(path.relative_to(SRC).with_suffix("").parts)


def _trees(*roots: str):
    for root in roots:
        for path in sorted((SRC / root).rglob("*.py")):
            yield path, ast.parse(path.read_text(encoding="utf-8"))


def _literal_strings(node: ast.AST) -> set[str]:
    if isinstance(node, (ast.Set, ast.List, ast.Tuple)):
        return {e.value for e in node.elts if isinstance(e, ast.Constant) and isinstance(e.value, str)}
    if isinstance(node, ast.Dict):
        return {k.value for k in node.keys if isinstance(k, ast.Constant) and isinstance(k.value, str)}
    return set()


def _source_facts() -> dict:
    sites, adapter_literals = [], []
    for path, tree in _trees("logic", "gui", "tui"):
        module = _module(path)
        for node in ast.walk(tree):
            names = _literal_strings(node)
            if names >= GATED:
                sites.append([module, sorted(names & GATED)])
            if module.split(".")[0] in ("gui", "tui") and names & (GATED | EDIT_GATED):
                adapter_literals.append(module)
    readers, own = [], []
    for module in ("gui.bridge", "tui.approval"):
        tree = ast.parse((SRC / (module.replace(".", "/") + ".py")).read_text(encoding="utf-8"))
        imported = sorted(
            alias.name for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)
            and node.module == "logic.common.allowances" for alias in node.names)
        readers.append([module, imported])
    for path, tree in _trees("gui", "tui"):
        for node in ast.walk(tree):
            if isinstance(node, ast.Import) and any(a.name == "shlex" for a in node.names):
                own.append(_module(path))
            if isinstance(node, ast.ImportFrom) and node.module in ("shlex",):
                own.append(_module(path))
            if (isinstance(node, ast.ImportFrom) and node.module == "logic.common.allowances"
                    and any(a.name.startswith("_") for a in node.names)):
                own.append(_module(path))
    yolo_assign, yolo_modules = [], set()
    for path, tree in _trees("logic", "gui", "tui"):
        for node in ast.walk(tree):
            if isinstance(node, ast.Attribute) and node.attr == "_yolo":
                yolo_modules.add(_module(path))
    bridge = ast.parse((SRC / "gui" / "bridge.py").read_text(encoding="utf-8"))
    for fn in ast.walk(bridge):
        if isinstance(fn, ast.FunctionDef):
            for node in ast.walk(fn):
                if isinstance(node, ast.Assign) and any(
                        isinstance(t, ast.Attribute) and t.attr == "_yolo" for t in node.targets):
                    yolo_assign.append([fn.name, ast.unparse(node.value)])
    tui_uses = set()
    for _path, tree in _trees("tui"):
        for node in ast.walk(tree):
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Attribute) \
                    and node.value.attr == "_workspace_rules":
                tui_uses.add(node.attr)
            if isinstance(node, ast.Attribute) and isinstance(node.value, ast.Name) \
                    and node.value.id == "AllowanceFile":
                tui_uses.add(node.attr)
    commands = (SRC / "tui" / "commands.py").read_text(encoding="utf-8")
    tools_fn = next(n for n in ast.walk(ast.parse(commands))
                    if isinstance(n, ast.FunctionDef) and n.name == "_tools")
    lists_workspace = "workspace_allowed" in ast.unparse(tools_fn)
    writers = []
    for module, cls, mutated, saver, skip in (
        ("gui.bridge", "SessionBridge", "allowances", "_keep_allowances", {"__init__"}),
        ("tui.approval", "TerminalApprovalGate", "_always_allow", "_save", {"__init__", "adopt"}),
    ):
        tree = ast.parse((SRC / (module.replace(".", "/") + ".py")).read_text(encoding="utf-8"))
        klass = next(n for n in ast.walk(tree) if isinstance(n, ast.ClassDef) and n.name == cls)
        for fn in klass.body:
            if not isinstance(fn, ast.FunctionDef) or fn.name in skip:
                continue
            changes = any(
                (isinstance(n, ast.Subscript) and isinstance(n.ctx, ast.Store)
                 and isinstance(n.value, ast.Attribute) and n.value.attr == mutated)
                or (isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                    and n.func.attr in ("pop", "clear", "update", "setdefault")
                    and isinstance(n.func.value, ast.Attribute) and n.func.value.attr == mutated)
                for n in ast.walk(fn))
            if changes:
                saves = any(isinstance(n, ast.Call) and isinstance(n.func, ast.Attribute)
                            and n.func.attr == saver for n in ast.walk(fn))
                writers.append([f"{module}.{cls}.{fn.name}", saves])
    return {
        "gated_set_sites": sites,
        "adapter_gated_literals": sorted(set(adapter_literals)),
        "offer_readers": readers,
        "adapter_own_pattern_code": sorted(set(own)),
        "yolo_assignments": yolo_assign,
        "yolo_modules": sorted(yolo_modules),
        "tui_allowance_file_uses": sorted(tui_uses),
        "tools_lists_workspace": lists_workspace,
        "rule_writers": sorted(writers),
    }


@mirrors("logic.common.approval.ApprovalPolicy.default")
@mirrors("logic.common.approval.requires_approval")
def test_fact_tables_match_source(model):
    assert model("approval_facts") == _source_facts()
