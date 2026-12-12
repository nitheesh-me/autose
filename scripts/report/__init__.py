"""The verified-SE report: static HTML pages built from one assembled JSON model.

Layers, each a module here:

  inputs     read what already exists (coverage.json, correspondence.json, claim files,
             Decision Records, Lean sources, src/, tests/, git, the GitHub cache)
  coverage   coverage.py's data (lines, branch arcs, per-test contexts) per source file
  assemble   one JSON-ready model: link resolution, branch marks, history, missing links
  models     optional local models (Ollama), every answer cached by input hash
  highlight  small tokenizers for Python and Lean
  render     the pages, from the model alone
  cli        `python3 scripts/report.py`
"""

from __future__ import annotations

from .cli import main

__all__ = ["main"]
