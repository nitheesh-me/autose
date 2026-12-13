"""Load ``src/`` through mypy and keep the typed trees (Charon's role)."""

from __future__ import annotations

import pathlib
from dataclasses import dataclass

from mypy import build
from mypy.modulefinder import BuildSource
from mypy.nodes import Expression, MypyFile
from mypy.options import Options
from mypy.types import Type

ROOT = pathlib.Path(__file__).resolve().parents[2]
SRC = ROOT / "src"


@dataclass
class Program:
    trees: dict[str, MypyFile]
    types: dict[Expression, Type]
    paths: dict[str, pathlib.Path]


def module_name(path: pathlib.Path) -> str:
    rel = path.relative_to(SRC).with_suffix("")
    parts = list(rel.parts)
    if parts[-1] == "__init__":
        parts.pop()
    return ".".join(parts)


def all_modules() -> dict[str, pathlib.Path]:
    out = {}
    for p in sorted(SRC.rglob("*.py")):
        if "egg-info" in str(p) or "__pycache__" in str(p):
            continue
        out[module_name(p)] = p
    return out


def load(modules: list[str] | None = None) -> Program:
    """Type-check ``modules`` (default: all of ``src/``) and keep their trees and types."""
    every = all_modules()
    chosen = every if modules is None else {m: every[m] for m in modules}
    options = Options()
    options.export_types = True
    options.preserve_asts = True
    options.incremental = False
    options.mypy_path = [str(SRC)]
    options.python_version = (3, 11)
    options.follow_imports = "silent"
    options.ignore_missing_imports = True
    sources = [BuildSource(str(p), m, None) for m, p in chosen.items()]
    result = build.build(sources, options)
    trees = {m: result.graph[m].tree for m in chosen if m in result.graph}
    return Program(trees=trees, types=result.types, paths=chosen)
