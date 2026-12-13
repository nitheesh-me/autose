"""Regression tests for the Decision Records' own divergences from DR-001 the model found.

Each test asserts what DR-001 says. It fails today, so it is marked `xfail(strict=True)`: a fix
turns it into an unexpected pass, which fails the suite until the marker is removed.
"""

from __future__ import annotations

import re
from pathlib import Path

import pytest

#: Where each finding is reported.
REPORTS = {1: "nitheesh-me/autose#217", 2: "nitheesh-me/autose#218"}

RECORDS = Path(__file__).resolve().parents[2] / "docs" / "DecisionRecords"


def finding(n: int):
    return pytest.mark.xfail(strict=True, reason=f"model finding, Records-{n} ({REPORTS.get(n)})")


@finding(1)
def test_every_record_has_alternatives_considered():
    """DR-001.c3, nitheesh-me/autose#217 — `AutoSE.Records.records_lack_alternatives`."""
    lacking = [p.name[:6] for p in sorted(RECORDS.glob("DR-*.md"))
               if not re.search(r"^## Alternatives considered\b", p.read_text(encoding="utf-8"), re.M)]
    assert lacking == []


@finding(2)
def test_a_superseding_record_names_what_it_replaces():
    """DR-001.c1, nitheesh-me/autose#218 — `AutoSE.Records.dr083_does_not_name_dr054`. DR-083 replaces DR-054's stage
    list (Design → Plan → Execute → Validate becomes Design → Plan → Execute)."""
    text = next(RECORDS.glob("DR-083-*.md")).read_text(encoding="utf-8")
    assert "DR-054" in text
