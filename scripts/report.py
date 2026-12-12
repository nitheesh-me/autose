#!/usr/bin/env python3
"""Generate the verified-SE report as static HTML: coverage, correspondence and correlation.

    python3 scripts/report.py --out build/report [--models] [--open]

See scripts/report/README.md. The package lives in scripts/report/; it is loaded under the
name `autose_report` so that it never shadows anything else on sys.path.
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path
from types import ModuleType

HERE = Path(__file__).resolve().parent / "report"


def _load() -> ModuleType:
    spec = importlib.util.spec_from_file_location(
        "autose_report", HERE / "__init__.py", submodule_search_locations=[str(HERE)])
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    sys.modules["autose_report"] = module
    spec.loader.exec_module(module)
    return module


if __name__ == "__main__":
    sys.exit(_load().main())
