"""Differential tests for `AutoSEModel/Dashboard/Usage.lean` (DR-041, amended by DR-055): the
Usage tab and the context meter, run in node from the page's own scripts, against the model."""

from __future__ import annotations

import json
import shutil
import subprocess
from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

STATIC = Path(__file__).resolve().parents[2] / "src" / "gui" / "static"
SETTINGS = settings(max_examples=40, deadline=None)

# `usagePanelMarkup` with its helpers from inspector.js, and `finishRun` from app.js, with the
# rest of the page stubbed: the panel's markup says whether a run's table and bars are drawn
# and how many turn bars; `finishRun` leaves the meter in `lastPromptTokens`.
_RUN = r"""
const vm = require("node:vm");
const fs = require("node:fs");
const [inspector, app, cases] = JSON.parse(fs.readFileSync(0, "utf8"));
const cut = (source, name) => {
  const start = source.indexOf(`function ${name}(`);
  return source.slice(start, source.indexOf("\n}\n", start) + 3);
};
const out = [];
for (const c of cases) {
  const context = {
    out: {}, escapeHtml: (s) => String(s), formatCount: (n) => String(n), humanize: (s) => s,
    elideMiddle: (s) => s, formatDuration: (ms) => String(ms),
    desk: () => c.seat, isFocused: () => true, stopTimer() {}, receiptTone: () => "",
    receiptMarkup: () => "", receiptCache: new Map(), scrollToBottom() {}, reactToFinish() {},
    document: { hidden: true },
  };
  vm.createContext(context);
  const code = ["usagePanelMarkup", "usageTile", "contextBarsMarkup", "shareBarMarkup"]
    .map((name) => cut(inspector, name)).join("") + cut(app, "finishRun") +
    `let lastPromptTokens = ${c.prev};
     const markup = usagePanelMarkup(${JSON.stringify(c.view)});
     out.detail = markup.includes("usage-table");
     out.bars = markup.split('class="usage-turn"').length - 1;
     finishRun("s", ${JSON.stringify(c.turn)});
     out.meter = lastPromptTokens;`;
  vm.runInContext(code, context);
  out.push(context.out);
}
process.stdout.write(JSON.stringify(out));
"""


def _page(cases: list[dict]) -> list[dict]:
    node = shutil.which("node")
    if node is None:
        pytest.skip("node is not installed")
    sources = [(STATIC / name).read_text(encoding="utf-8") for name in ("inspector.js", "app.js")]
    result = subprocess.run([node, "-e", _RUN], input=json.dumps([*sources, cases]),
                            capture_output=True, text=True, encoding="utf-8", timeout=60,
                            check=False)
    assert result.returncode == 0, result.stderr
    return json.loads(result.stdout)


ROUND = st.tuples(st.sampled_from([0, 0, 7, 120]), st.sampled_from([0, 5, 90]))
CASE = st.fixed_dictionaries({
    "present": st.booleans(), "stored": st.booleans(), "loaded": st.booleans(),
    "rounds": st.lists(ROUND, max_size=3), "totals": st.lists(st.sampled_from([0, 3, 40]), max_size=4),
    "seen": st.booleans(), "turn_prompt": st.sampled_from([0, 500]), "prev": st.sampled_from([0, 11]),
})


@SETTINGS
@given(cases=st.lists(CASE, min_size=1, max_size=15))
def test_usage_panel_and_meter(model, cases):
    """DR-041.c1 and c2: what the Usage tab draws for a run and the turns, and the meter at
    the end of a turn."""
    page_cases = []
    for c in cases:
        rounds = [{"stage": "execute", "prompt": p, "completion": 1, "estimated": e, "limit": 0}
                  for p, e in c["rounds"]]
        run = ({"rounds": rounds, "stored": c["stored"], "loaded": c["loaded"], "label": "Run",
                "stages": [], "stageTimes": {}, "running": False} if c["present"] else None)
        turns = [{"index": i, "prompt": "p", "total": t} for i, t in enumerate(c["totals"])]
        seat = {"run": {"rounds": rounds, "node": {"dataset": {}}}} if c["seen"] else {"run": None}
        page_cases.append({"view": {"run": run, "turns": turns, "session": {}}, "seat": seat,
                           "turn": {"index": 0, "usage": {"prompt_tokens": c["turn_prompt"]}},
                           "prev": c["prev"]})
    for c, seen in zip(cases, _page(page_cases), strict=True):
        lean = model("usage_panel", present=c["present"], stored=c["stored"], loaded=c["loaded"],
                     rounds=len(c["rounds"]), totals=c["totals"])
        assert lean == {"detail": seen["detail"], "bars": seen["bars"]}, c
        meter = model("usage_meter", rounds=[list(r) for r in c["rounds"]] if c["seen"] else [],
                      turn_prompt=c["turn_prompt"], prev=c["prev"])
        assert meter == seen["meter"], c


def test_no_page_script_writes_an_inline_style(model):
    """DR-041.c3, over every script in the page's folder."""
    writing = sorted(p.name for p in STATIC.glob("*.js")
                     if 'style="' in p.read_text(encoding="utf-8"))
    assert model("usage_inline_styles") == writing
