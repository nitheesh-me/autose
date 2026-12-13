"""The Decision Records as `AutoSEModel/Records/Format.lean` states them (DR-001), read from
`docs/DecisionRecords/`."""

from __future__ import annotations

import re
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[2] / "docs" / "DecisionRecords"
_METADATA = ("Status", "Date", "Decision owners", "Scope")


def _records() -> dict[str, str]:
    return {p.name[:6]: p.read_text(encoding="utf-8") for p in sorted(RECORDS.glob("DR-*.md"))}


def facts(required: list[str]) -> dict:
    records = _records()
    superseded = []
    for number, text in records.items():
        status = re.search(r"^- \*\*Status:\*\* (.*)$", text, re.M)
        found = status and re.match(r"Superseded by (DR-\d{3})", status.group(1))
        if found:
            superseded.append([number, found.group(1)])
    references = [[successor, sorted(set(re.findall(r"DR-\d{3}", records[successor])) - {successor})]
                  for successor in dict.fromkeys(s for _, s in superseded)]
    return {
        "superseded_by": superseded,
        "references": references,
        "misnamed": [p.name for p in sorted(RECORDS.iterdir())
                     if p.name != "README.md" and not re.fullmatch(r"DR-\d{3}-[a-z0-9-]+\.md", p.name)],
        "bad_titles": [n for n, t in records.items() if not t.startswith(f"# {n}: ")],
        "missing_metadata": [n for n, t in records.items()
                             if any(not re.search(rf"^- \*\*{k}:\*\*", t, re.M) for k in _METADATA)],
        "missing_sections": [[n, missing] for n, t in records.items()
                             if (missing := [s for s in required
                                             if not re.search(rf"^## {s}\b", t, re.M)])],
    }


def test_records_facts(model):
    """DR-001.c1-c3: the facts the model states about the records are the records'."""
    lean = model("records_facts")
    seen = facts(lean["required_sections"])
    for key, value in seen.items():
        assert lean[key] == value, key
