"""Differential tests for `AutoSEModel/Dashboard/Palette.lean` (DR-060): the command menu's
rules, from palette.js run in node (`tests.test_gui._run_palette`), against the model."""

from __future__ import annotations

import json
import re
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from tests.test_gui import _run_palette  # noqa: E402

STATIC = Path(__file__).resolve().parents[2] / "src" / "gui" / "static"
SETTINGS = settings(max_examples=25, deadline=None)

SUBJECT = st.one_of(
    st.text(alphabet="ab -|", min_size=1, max_size=8).map(lambda s: "x" + s + "y"),
    st.integers(150, 170).map(lambda n: "p" * n),
    st.sampled_from(["pytest -q\nrm -rf build", "a\rb", "x" * 160, "x" * 161]),
)


@SETTINGS
@given(asks=st.lists(st.tuples(SUBJECT, st.booleans()), min_size=1, max_size=4))
def test_ask_rows(model, asks):
    """DR-060.c2, c3: the rows offered for each waiting call."""
    approvals = [{"id": f"a{i}", "session": "s-1", "tool": "run_command",
                  "arguments": {"command": subject},
                  "allow": {"tool": "run_command", "pattern": subject, "label": "x"} if allow else None}
                 for i, (subject, allow) in enumerate(asks)]
    out = _run_palette(
        f"approvals = {json.dumps(approvals)};"
        r"""
const commands = paletteCommands();
out.rows = approvals.map((r) => commands.filter((c) => c.id.startsWith(`ask:${r.id}:`))
  .map((c) => c.id.split(":")[2]));
""")
    for (subject, allow), rows in zip(asks, out["rows"], strict=True):
        assert model("palette_ask_rows", subject=subject.strip(), allow=allow) == rows


@SETTINGS
@given(review=st.booleans(), focused_waits=st.booleans(), others=st.lists(st.booleans(), max_size=3))
def test_plan_rows(model, review, focused_waits, others):
    """DR-060.c3: a plan is approved from the menu only when it is the one on screen."""
    open_ = [{"session_id": "s-1", "title": "One", "plan_waiting": focused_waits}] + [
        {"session_id": f"s-{i + 2}", "title": "T", "plan_waiting": w} for i, w in enumerate(others)]
    scenario = (f"state.open = {json.dumps(open_)};"
                + (f"state.pending_plan = {json.dumps({'id': 'p', 'files_changed': []})};" if review else "")
                + r"""
out.rows = paletteCommands().filter((c) => /^plan(-in)?:/.test(c.id)).map((c) => c.id.split(":")[0]);
""")
    out = _run_palette(scenario)
    elsewhere = sum(others) + (1 if focused_waits and not review else 0)
    assert model("palette_plan_rows", on_screen=review, elsewhere=elsewhere) == out["rows"]


STATE = st.fixed_dictionaries({
    "asks": st.integers(0, 2), "running": st.booleans(), "stopping": st.booleans(),
    "held": st.booleans(), "history": st.booleans(), "edits": st.booleans(),
})


@SETTINGS
@given(s=STATE)
def test_default_row_and_this_run(model, s):
    """DR-060.c4, c6: the row Enter runs before anything is typed, and what "This run" shows as
    unavailable during and after a run."""
    approvals = [{"id": f"a{i}", "session": "s-1", "tool": "run_command",
                  "arguments": {"command": "pytest -q"}, "allow": None} for i in range(s["asks"])]
    history = [{"index": 0, "changes": [{"path": "a.py"}]}] if s["history"] else []
    steps = [{"type": "tool", "tool": "write_file", "status": "done"}] if s["edits"] else []
    open_ = [{"session_id": "s-1", "title": "One", "queue_held": s["held"], "queued": 1}]
    out = _run_palette(
        f"approvals = {json.dumps(approvals)}; state.running = {json.dumps(s['running'])};"
        f"state.history = {json.dumps(history)}; state.open = {json.dumps(open_)};"
        f"globalThis.focusedRun = () => ({{ steps: {json.dumps(steps)} }});"
        + ("pendingStops.add('s-1');" if s["stopping"] else "")
        + r"""
openPalette();
out.rows = paletteView.shown.map((c) => [Boolean(c.unavailable), Boolean(c.deliberate)]);
out.active = paletteView.active;
const row = (id) => paletteView.commands.find((c) => c.id === id);
out.diff = row("run:diff").unavailable;
out.undo = row("run:undo").unavailable;
""")
    assert model("palette_default_row", rows=out["rows"], typed=False) == out["active"]
    edits = 1 if s["edits"] and s["running"] else 0
    assert model("palette_this_run", running=s["running"], changed=1 if s["history"] else 0,
                 edits=edits) == {"diff": out["diff"], "undo": out["undo"]}


@SETTINGS
@given(steps=st.lists(st.tuples(st.sampled_from(["go:a", "go:b", "run:diff", "x", "y", "z", "w"]),
                                st.booleans()), max_size=10))
def test_recent(model, steps):
    """DR-060.c5: the commands used last, newest first, five at most; one-off answers never."""
    out = _run_palette(
        f"paletteView.recent = []; for (const [id, remember] of {json.dumps(steps)}) "
        "paletteRemember({ id, remember }); out.recent = paletteView.recent;")
    assert model("palette_remember",
                 steps=[{"id": i, "remember": r} for i, r in steps]) == out["recent"]


def _key(call: list) -> list:
    """`(function, what it is given)` for a recorded call."""
    name, *args = call
    if name == "post":
        return [name, f"{args[0]} {args[1].get('action', '')}"]
    if name == "decide":
        return [name, args[1]]
    if name == "click":
        return [name, args[0]]
    return [name, json.dumps(args[0]) if args and not isinstance(args[0], str) else (args[0] if args else "")]


def _justified(control: list) -> bool:
    """Whether the page's own sources do this: the same call or a click on that control."""
    name, given = control
    app = (STATIC / "app.js").read_text(encoding="utf-8")
    page = (STATIC / "index.html").read_text(encoding="utf-8")
    others = "".join(p.read_text(encoding="utf-8") for p in STATIC.glob("*.js") if p.name != "palette.js")
    if name == "decide":
        return f'data-decide="{given}"' in app
    if name == "post":
        endpoint, action = given.split(" ")
        if endpoint == "/api/plan":
            return f'data-plan-action="{action}"' in app and 'post("/api/plan"' in app
        return re.search(rf'post\("{re.escape(endpoint)}", {{ action: "{action}"', app) is not None
    if name == "click":
        if given.startswith("[data-tier="):
            return "data-tier=" in app
        return f'id="{given}"' in page
    defined = re.search(rf"\bfunction {name}\(", others) is not None
    # Called, or handed to a control as its handler, somewhere besides its definition.
    # A toggle the menu sends as its new value, the page's control as `!current`.
    forms = [given, json.dumps(given)] + (["!"] if given in ("true", "false") else [])
    called = (len(re.findall(rf"\b{name}\b", others)) >= 2 if not given
              else any(re.search(rf"\b{name}\({re.escape(form)}", others) for form in forms))
    return defined and called


def test_commands_call_page_functions(model):
    """DR-060.c1: every command the menu offers runs without failing, and what it does (the
    function it calls with its telling argument, or the control it clicks) is something the
    page's own controls do."""
    out = _run_palette(
        r"""
approvals = [{ id: "a", session: "s-1", tool: "run_command", arguments: { command: "ls" },
  allow: { tool: "run_command", pattern: "ls", label: "ls" } }];
state.running = true;
state.pending_plan = { id: "p", files_changed: [] };
state.history = [{ index: 0, changes: [{ path: "a.py" }] }];
state.open = [{ session_id: "s-1", title: "One", queue_held: true, queued: 1 },
              { session_id: "s-2", title: "Two", plan_waiting: true, waiting: 2 }];
// Every control can be pressed, and what is pressed is recorded; so are fetches.
const pressable = (id) => { const node = el(id); node.click = () => calls.push(["click", id]); return node; };
["clear-history", "new-session", "toggle-theme", "review-plans", "toggle-inspector"].forEach(pressable);
dom.newSession.click = () => calls.push(["click", "new-session"]);
dom.tier.querySelector = (selector) => ({ click: () => calls.push(["click", selector]) });
globalThis.fetch = (...args) => calls.push(["fetch", ...args]);
globalThis.setYolo = record("setYolo");
const seen = [];
out.failed = [];
for (const command of paletteCommands()) {
  calls.length = 0;
  try { command.run(); } catch (error) { out.failed.push([command.id, String(error)]); }
  calls.forEach((call) => seen.push(JSON.parse(JSON.stringify(call))));
}
out.calls = seen;
""")
    assert out["failed"] == []
    observed = sorted({tuple(_key(call)) for call in out["calls"]})
    lean = model("palette_calls")
    assert sorted(tuple(c) for c in lean["calls"]) == observed
    for control in lean["controls"]:
        assert _justified(control), control
