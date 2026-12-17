#import "_style.typ": lanes
#lanes(
  title: [A plan naming a symlink loop stops Execute (Python 3.11, 3.12)],
  claim: [DR-069.c1: keep the path-like tokens that are files inside the workspace],
  input: [the plan says `loop.py`; `loop.py` is a symlink to itself],
  expected: ([`loop.py` is not a file], [it is skipped], [Execute starts],),
  actual: ([`Workspace.resolve` calls `Path.resolve`], [`RuntimeError: Symlink loop`], [not caught by `named_files`], [the run fails],),
)
