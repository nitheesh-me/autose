"""Differential tests of the `settings:` section (DR-021, as amended 2026-12-17): the Lean model
in `AutoSEModel/Providers/Settings.lean` against `logic.settings`."""

from __future__ import annotations

import pytest

pytest.importorskip("hypothesis")
from hypothesis import given, settings
from hypothesis import strategies as st

from logic import settings as settings_module
from logic.errors import ConfigurationError
from logic.settings import SETTINGS, Setting, check_setting, read_settings, setting

from .conftest import mirrors

PSETTINGS = settings(max_examples=300, deadline=None)

#: A few keys of each kind, and one that is no setting.
KEYS = ["git.timeout_seconds", "git_log.max_count", "read_file.default_max_lines",
        "processes.stop_grace_seconds", "inference.repeat_ratio", "web.user_agent",
        "shell.max_nesting", "no.such_setting"]

#: Which part of `check_setting`'s message names each refusal in the model.
REFUSALS = {
    "unknown setting": "unknown", "non-empty string": "not_text", "one line": "not_one_line",
    "must be a number": "not_number", "whole number": "not_whole", "finite": "not_finite",
    "at least": "below_minimum", "at most 1": "above_one",
}

values = st.one_of(
    st.integers(-300, 300).map(lambda n: n / 100),
    st.integers(-3, 300),
    st.sampled_from([float("nan"), float("inf"), True, None, ["x"]]),
    st.text(alphabet="ab \t\r\n\x07", max_size=4),
)


def _hundredths(spec: Setting) -> int:
    return round(spec.minimum * 100)


def _spec_json(spec: Setting) -> dict:
    return {"kind": spec.kind, "minimum": _hundredths(spec), "fraction": spec.fraction}


def _value_json(value) -> dict:
    if isinstance(value, bool):
        return {"t": "bool"}
    if isinstance(value, (int, float)):
        finite = value == value and value not in (float("inf"), float("-inf"))
        return {"t": "num", "h": round(value * 100) if finite else 0,
                "whole": finite and float(value).is_integer(), "finite": finite}
    if isinstance(value, str):
        return {"t": "str", "blank": not value.strip(),
                "control": any(ord(c) < 0x20 or ord(c) == 0x7F for c in value)}
    return {"t": "other"}


@mirrors("logic.settings.check_setting")
@PSETTINGS
@given(key=st.sampled_from(KEYS), value=values)
def test_settings_check(model, key, value):
    try:
        check_setting(key, value)
        got = None
    except ConfigurationError as exc:
        got = next(tag for words, tag in REFUSALS.items() if words in str(exc))
    specs = [[k, _spec_json(SETTINGS[k])] for k in KEYS if k in SETTINGS]
    assert model("settings_check", specs=specs, key=key, value=_value_json(value)) == got


pairs = st.lists(st.tuples(st.sampled_from(KEYS[:-1]), st.integers(1, 4)), max_size=6)


def _section(entries: list[tuple[str, int]]) -> dict:
    section: dict[str, dict[str, int]] = {}
    for key, value in entries:
        group, name = key.split(".", 1)
        section.setdefault(group, {})[name] = value
    return section


def _flat(entries: list[tuple[str, int]]) -> list[list]:
    """As a dict keeps them: the last value of a key, at its first place."""
    out: dict[str, int] = {}
    for key, value in entries:
        out[key] = value
    return [[k, v] for k, v in out.items()]


@mirrors("logic.settings.read_settings")
@PSETTINGS
@given(own=pairs, workspace=pairs)
def test_settings_read(model, own, workspace):
    # Values any number setting here accepts: whole, 1 to 4, so no fraction or string.
    def usable(key: str) -> bool:
        return SETTINGS[key].kind != "str" and not SETTINGS[key].fraction

    own = [(k, v) for k, v in own if usable(k)]
    workspace = [(k, v) for k, v in workspace if usable(k)]
    got_values, got_decided, warnings = read_settings(_section(own), _section(workspace), "f")
    ok = [k for k in KEYS if k in SETTINGS and SETTINGS[k].workspace]
    want = model("settings_read", ok=ok, own=_flat(own), workspace=_flat(workspace))
    assert want["values"] == [[k, v] for k, v in got_values.items()]
    assert want["decided"] == [[k, v] for k, v in got_decided.items()]
    assert [f"settings.{k} in f is ignored: only your own config file can change it."
            for k in want["warnings"]] == list(warnings)


@mirrors("logic.settings.setting")
@PSETTINGS
@given(entries=pairs, key=st.sampled_from(KEYS[:-1]), default=st.integers(1, 9),
       given_=st.one_of(st.none(), st.integers(1, 9)))
def test_settings_get(model, entries, key, default, given_):
    flat = _flat(entries)
    settings_module.configure_settings(dict(flat))
    try:
        got = setting(key, default) if given_ is None else setting(key, default, given_)
    finally:
        settings_module.configure_settings({})
    assert model("settings_get", values=flat, key=key, default=default, given=given_) == got
