"""The Lean model of the sandbox's mount table (`spec/AutoSEModel/Tools/Sandbox.lean`) agrees
with the Python (DR-086).

Hypothesis draws workspaces, home directories and the lists `_policy_inputs` would have chosen,
from a small set of names so that paths overlap often; the Python `mount_table` and
`resolve_mount` and their Lean mirrors (`autose-model`'s `sandbox_*` cases) must agree. A path
is its components after `/` on the Lean side.

What the model does not cover, and the tests in `tests/test_sandbox.py` do: which paths exist
(`_policy_inputs`), the bubblewrap flags each entry becomes (`_flags`), and what the kernel does
with them.
"""

from __future__ import annotations

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from logic.common.sandbox import Mount, mount_table, resolve_mount  # noqa: E402

from .conftest import mirrors  # noqa: E402

NAMES = st.sampled_from(["home", "me", "proj", "tmp", "run", ".ssh", ".git", "hooks", "a", "b"])
COMPONENTS = st.lists(NAMES, max_size=4)
PATHS = st.lists(COMPONENTS, max_size=3)


def text(components: list[str]) -> str:
    return "/" + "/".join(components)


def parts(path: str) -> list[str]:
    return [part for part in path.split("/") if part]


def as_json(table: list[Mount]) -> list[dict]:
    return [{"kind": mount.kind, "path": parts(mount.path)} for mount in table]


@mirrors("logic.common.sandbox.mount_table")
@settings(max_examples=300, deadline=None)
@given(
    root=COMPONENTS,
    homes=PATHS,
    tools=PATHS,
    caches=PATHS,
    run_keep=PATHS,
    shown=PATHS,
    pinned=PATHS,
    protected=PATHS,
    hidden=PATHS,
)
def test_mount_table(model, root, homes, tools, caches, run_keep, shown, pinned, protected, hidden):
    python = mount_table(
        text(root),
        homes=[text(p) for p in homes],
        tools=[text(p) for p in tools],
        caches=[text(p) for p in caches],
        run_keep=[text(p) for p in run_keep],
        shown=[text(p) for p in shown],
        pinned=[text(p) for p in pinned],
        protected=[text(p) for p in protected],
        hidden=[text(p) for p in hidden],
    )
    lean = model(
        "sandbox_mount_table",
        root=root,
        homes=homes,
        tools=tools,
        caches=caches,
        run_keep=run_keep,
        shown=shown,
        pinned=pinned,
        protected=protected,
        hidden=hidden,
    )
    assert lean == as_json(python)


KINDS = st.sampled_from(["ro", "rw", "tmpfs", "dev", "proc", "hide", "overlay"])


@mirrors("logic.common.sandbox.resolve_mount")
@settings(max_examples=300, deadline=None)
@given(table=st.lists(st.tuples(KINDS, COMPONENTS), max_size=6), path=COMPONENTS)
def test_resolve_mount(model, table, path):
    mounts = [Mount(kind, text(components)) for kind, components in table]
    python = resolve_mount(mounts, text(path))
    lean = model(
        "sandbox_resolve",
        table=[{"kind": kind, "path": components} for kind, components in table],
        path=path,
    )
    assert lean == (None if python is None else as_json([python])[0])


def test_components_are_compared_whole():
    """`/home/me` is not above `/home/meg`: the Python compares whole components, as the model's
    `isPrefixOf` on component lists does."""
    table = [Mount("ro", "/"), Mount("tmpfs", "/home/me")]
    assert resolve_mount(table, "/home/meg/x") == Mount("ro", "/")
    assert resolve_mount(table, "/home/me/x") == Mount("tmpfs", "/home/me")
