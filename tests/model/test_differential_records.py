"""The Decision Records as `AutoSEModel/Records/Format.lean` states them (DR-001), read from
`docs/DecisionRecords/`."""

from __future__ import annotations

import re
import tomllib
from pathlib import Path

RECORDS = Path(__file__).resolve().parents[2] / "docs" / "DecisionRecords"
CLAIMS = Path(__file__).resolve().parents[2] / "spec" / "claims"
_METADATA = ("Status", "Date", "Decision owners", "Scope")


def _records() -> dict[str, str]:
    return {p.name[:6]: p.read_text(encoding="utf-8") for p in sorted(RECORDS.glob("DR-*.md"))}


def facts(required: list[str]) -> dict:
    records = _records()
    pairs = set()
    for number, text in records.items():
        status = re.search(r"^- \*\*Status:\*\* (.*)$", text, re.M)
        for successor in re.findall(r"[Ss]uperseded by \[?(DR-\d{3})", status.group(1) if status else ""):
            pairs.add((number, successor))
        scope = re.search(r"^- \*\*Scope:\*\* (.*)$", text, re.M)
        for listed in re.findall(r"Supersedes ((?:DR-\d{3}(?:, | and )?)+)", scope.group(1) if scope else ""):
            for replaced in re.findall(r"DR-\d{3}", listed):
                pairs.add((replaced, number))
    for path in sorted(CLAIMS.glob("DR-*.toml")):
        register = tomllib.loads(path.read_text(encoding="utf-8"))
        for claim in register["claim"]:
            for successor in re.findall(r"[Ss]uperseded by (DR-\d{3})", claim.get("reason", "")):
                pairs.add((register["dr"], successor))
    supersessions = [[x, y, x in records.get(y, "")] for x, y in sorted(pairs) if x != y]
    return {
        "supersessions": supersessions,
        "misnamed": [p.name for p in sorted(RECORDS.iterdir())
                     if p.name != "README.md" and not re.fullmatch(r"DR-\d{3}-[a-z0-9-]+\.md", p.name)],
        "bad_titles": [n for n, t in records.items() if not t.startswith(f"# {n}: ")],
        "missing_metadata": [n for n, t in records.items()
                             if any(not re.search(rf"^- \*\*{k}:\*\*", t, re.M) for k in _METADATA)],
        "bad_statuses": [n for n, t in records.items()
                         if not re.search(r"^- \*\*Status:\*\* (Proposed|Accepted|Superseded by \[?DR-\d{3}|Deprecated)",
                                          t, re.M)],
        "missing_sections": [[n, missing] for n, t in records.items()
                             if (missing := [s for s in required
                                             if not re.search(rf"^## {s}\b", t, re.M)])],
    }


def test_records_facts(model):
    """DR-001.c1-c4: the facts the model states about the records are the records'."""
    lean = model("records_facts")
    seen = facts(lean["required_sections"])
    for key, value in seen.items():
        assert lean[key] == value, key
