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
    #: The files mypy read (the desugared tree, when desugaring).
    paths: dict[str, pathlib.Path]
    #: The original `src/` files, for line ranges and source hashes.
    originals: dict[str, pathlib.Path]
    #: Every module mypy loaded (the standard library's too), to look outside classes up.
    modules: dict[str, MypyFile] | None = None


def module_name(path: pathlib.Path, root: pathlib.Path = SRC) -> str:
    rel = path.relative_to(root).with_suffix("")
    parts = list(rel.parts)
    if parts[-1] == "__init__":
        parts.pop()
    return ".".join(parts)


def all_modules(root: pathlib.Path = SRC) -> dict[str, pathlib.Path]:
    out = {}
    for p in sorted(root.rglob("*.py")):
        if "egg-info" in str(p) or "__pycache__" in str(p):
            continue
        out[module_name(p, root)] = p
    return out


def load(modules: list[str] | None = None, root: pathlib.Path = SRC) -> Program:
    """Type-check ``modules`` (default: all of them) under ``root`` (``src/``, or the desugared
    tree) and keep their trees and types."""
    every = all_modules(root)
    chosen = every if modules is None else {m: every[m] for m in modules}
    originals = all_modules(SRC)
    options = Options()
    options.export_types = True
    options.preserve_asts = True
    options.incremental = False
    options.mypy_path = [str(root)]
    options.python_version = (3, 11)
    options.follow_imports = "silent"
    options.ignore_missing_imports = True
    # The bodies of unannotated functions typed too (their parameters `Any`), as mypy reads them.
    options.check_untyped_defs = True
    sources = [BuildSource(str(p), m, None) for m, p in chosen.items()]
    result = build.build(sources, options)
    trees = {m: result.graph[m].tree for m in chosen if m in result.graph}
    return Program(trees=trees, types=result.types, paths=chosen,
                   originals={m: originals.get(m, p) for m, p in chosen.items()},
                   modules={m: st.tree for m, st in result.graph.items() if st.tree is not None})
