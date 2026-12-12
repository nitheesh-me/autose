"""Differential tests for the dashboard's systemd unit (`spec/AutoSEModel/Dashboard/Service.lean`).
"""

from __future__ import annotations

from pathlib import Path

import pytest

hypothesis = pytest.importorskip("hypothesis")
from hypothesis import example, given, settings  # noqa: E402
from hypothesis import strategies as st  # noqa: E402

from gui import service  # noqa: E402

from .conftest import mirrors  # noqa: E402

ARGS = st.text(st.sampled_from(list("ab/% \t\"\\'$;-=.")), max_size=10)
PATHS = st.lists(st.text(st.sampled_from(list("ab% -")), min_size=1, max_size=4),
                 min_size=1, max_size=3).map(lambda parts: "/" + "/".join(
                     p for p in parts if p not in (".", "..")))


@mirrors("gui.service._quote")
@settings(max_examples=300, deadline=None)
@given(arg=ARGS)
@example(arg="")
def test_quote(model, arg):
    assert model("service_quote", arg=arg) == service._quote(arg)


@mirrors("gui.service.render_unit")
@settings(max_examples=100, deadline=None)
@given(python=ARGS, workspace=PATHS, port=st.integers(1, 65535),
       host=st.sampled_from(["127.0.0.1", "0.0.0.0", "a b"]),
       pythonpath=st.sampled_from(["", "/x", "/a b:/c%d"]))
def test_render_unit(model, python, workspace, port, host, pythonpath):
    text = service.render_unit(python=python, workspace=Path(workspace), port=port, host=host,
                               pythonpath=pythonpath)
    assert model("service_unit", python=python, workspace=str(Path(workspace)), port=port,
                 host=host, pythonpath=pythonpath) == text


@mirrors("gui.service.unit_path")
@pytest.mark.parametrize("xdg", [None, "", "/cfg", "/a b/c"])
def test_unit_path(model, monkeypatch, xdg):
    if xdg is None:
        monkeypatch.delenv("XDG_CONFIG_HOME", raising=False)
    else:
        monkeypatch.setenv("XDG_CONFIG_HOME", xdg)
    monkeypatch.setenv("HOME", "/home/me")
    args = {"home": str(Path.home())} | ({} if xdg is None else {"xdg": xdg})
    assert model("service_unit_path", **args) == str(service.unit_path())
