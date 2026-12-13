"""Differential tests for `AutoSEModel/Dashboard/Notify.lean` (DR-043, DR-045): the page's own
notification and tab-title code, run in node, against the model; and the model's tables against
the sources they come from."""

from __future__ import annotations

import json
import re
import shutil
import subprocess
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

ROOT = Path(__file__).resolve().parents[2]
STATIC = ROOT / "src" / "gui" / "static"
SETTINGS = settings(max_examples=60, deadline=None)

# notify.js, and `notifyAbout` and `renderWaitingCount` cut from app.js, in one context whose
# browser parts are stubs: a notification is "raised" when one is constructed.
_RUN = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [notify, app, cases] = JSON.parse(fs.readFileSync(0, "utf8"));
const cut = (source, name) => {
  const start = source.indexOf(`function ${name}(`);
  return source.slice(start, source.indexOf("\n}\n", start) + 3);
};
const out = [];
for (const c of cases) {
  let raised = 0;
  function Notification() { raised += 1; }
  Notification.permission = c.perm;
  const context = {
    window: { Notification: c.supported ? Notification : undefined, focus() {} },
    Notification,
    localStorage: { getItem: () => (c.wanted ? "on" : "off"), setItem() {} },
    document: { hidden: c.hidden, hasFocus: () => c.has_focus, title: "" },
    isFocused: () => c.focused_here, openEntry: () => null, post() {},
    state: { open: c.open || [] }, approvals: c.approvals || [],
  };
  vm.createContext(context);
  vm.runInContext(notify + cut(app, "notifyAbout") + cut(app, "renderWaitingCount"), context);
  vm.runInContext(`notifyAbout("s", { title: "t", body: "b", tag: "x", always: ${c.always} });`, context);
  vm.runInContext("renderWaitingCount();", context);
  out.push({ raised: raised > 0, title: context.document.title });
}
process.stdout.write(JSON.stringify(out));
"""


def _page(cases: list[dict]) -> list[dict]:
    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    sources = [(STATIC / name).read_text(encoding="utf-8") for name in ("notify.js", "app.js")]
    result = subprocess.run([node, "-e", _RUN], input=json.dumps([*sources, cases]),
                            capture_output=True, text=True, encoding="utf-8", timeout=60,
                            check=False)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


CASE = st.fixed_dictionaries({
    "supported": st.booleans(), "wanted": st.booleans(),
    "perm": st.sampled_from(["default", "granted", "denied"]),
    "hidden": st.booleans(), "focused_here": st.booleans(), "always": st.booleans(),
    "has_focus": st.booleans(),
    "approvals": st.integers(0, 2), "held": st.integers(0, 2), "plans": st.integers(0, 2),
    "empty_queue": st.booleans(),
})


@SETTINGS
@given(cases=st.lists(CASE, min_size=1, max_size=20))
def test_notifications_and_title(model, cases):
    """DR-043.c1, c3, c4: when a notification is raised, and the tab title."""
    page_cases = []
    for c in cases:
        open_ = ([{"queue_held": True, "queued": 1}] * c["held"]
                 + [{"plan_waiting": True}] * c["plans"]
                 # held with nothing queued is not waiting
                 + ([{"queue_held": True, "queued": 0}] if c["empty_queue"] else []))
        page_cases.append({**c, "always": "true" if c["always"] else "false",
                           "open": open_, "approvals": [{}] * c["approvals"]})
    page = _page(page_cases)
    for c, seen in zip(cases, page, strict=True):
        keys = ("supported", "wanted", "perm", "hidden", "focused_here", "always", "has_focus")
        assert model("notify_raises", **{k: c[k] for k in keys}) == seen["raised"], c
        assert model("notify_title", approvals=c["approvals"], held=c["held"],
                     plans=c["plans"]) == seen["title"], c


def _notify_frames(app: str) -> list[list]:
    """Each `case "frame":` whose handler calls `notifyAbout`, with the call's urgent and always."""
    frames = []
    for match in re.finditer(r'case "(\w+)":(.*?)(?=\n    case "|\n  }\n)', app, re.S):
        for call in re.finditer(r"notifyAbout\((.*?)\}\)", match.group(2), re.S):
            frames.append([match.group(1), "urgent: true" in call.group(1),
                           "always: true" in call.group(1)])
    return frames


def test_notification_facts(model):
    """DR-043.c2, c3, c5: the frames that raise one, and that the server and the notification
    script add nothing that leaves the machine."""
    facts = model("notify_facts")
    app = (STATIC / "app.js").read_text(encoding="utf-8")
    assert [[name, *flags] for name, flags in facts["frames"]] == _notify_frames(app)
    server = (ROOT / "src" / "gui" / "server.py").read_text(encoding="utf-8")
    assert facts["routes"] == re.findall(r'"(/api/[\w-]+)"', server)
    notify = (STATIC / "notify.js").read_text(encoding="utf-8")
    calls = [name for name in ("fetch(", "XMLHttpRequest", "WebSocket", "EventSource",
                               "sendBeacon") if name in notify]
    assert facts["network"] == calls
