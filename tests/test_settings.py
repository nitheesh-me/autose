"""The ``settings:`` section (DR-021): what it may hold, which file may hold
what, and that code reads the value set."""

from __future__ import annotations

import importlib

import pytest

from logic.config import load_config
from logic.errors import ConfigurationError
from logic.settings import (
    GROUPS,
    SETTINGS,
    check_setting,
    configure_settings,
    read_settings,
    setting,
)


@pytest.fixture(autouse=True)
def _no_ambient_config(monkeypatch, tmp_path):
    for name in ("AUTOSE_CONFIG", "AUTOSE_WORKSPACE"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "xdg"))
    monkeypatch.chdir(tmp_path)


@pytest.mark.parametrize("key", sorted(SETTINGS))
def test_each_default_is_the_constant_the_code_uses(key):
    spec = SETTINGS[key]
    module, name = spec.source.split(":")
    constant = getattr(importlib.import_module(module), name)
    assert type(constant) is type(spec.default)
    assert constant == spec.default
    assert key.split(".")[0] in GROUPS


def test_a_setting_reads_its_default_until_a_config_sets_it():
    assert setting("git.timeout_seconds", 30.0) == 30.0
    configure_settings({"git.timeout_seconds": check_setting("git.timeout_seconds", 90)})
    assert setting("git.timeout_seconds", 30.0) == 90.0
    assert isinstance(setting("git.timeout_seconds", 30.0), float)
    assert setting("git.timeout_seconds", 30.0, 5.0) == 5.0  # a caller's own value


def _setting_calls() -> list[tuple[str, str, str]]:
    """Every `setting("key", CONSTANT…)` in src/: the file, the key, the constant."""
    import ast
    from pathlib import Path

    found = []
    for path in Path(__file__).resolve().parents[1].joinpath("src").rglob("*.py"):
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                    and node.func.id == "setting" and len(node.args) >= 2
                    and isinstance(node.args[0], ast.Constant)):
                found.append((path.name, node.args[0].value, ast.unparse(node.args[1])))
    return found


def test_every_key_the_code_reads_is_a_setting_with_that_default():
    calls = _setting_calls()
    for file, key, constant in calls:
        assert key in SETTINGS, f"{file} reads {key!r}, which is not in SETTINGS"
        assert SETTINGS[key].source.endswith(":" + constant), (file, key, constant)
    assert {key for _, key, _ in calls} == set(SETTINGS)  # and every setting is read


@pytest.mark.parametrize(
    ("key", "value", "says"),
    [
        ("git.timout_seconds", 5, "unknown setting"),
        ("git.timeout_seconds", "5", "must be a number"),
        ("git.timeout_seconds", True, "must be a number"),
        ("git.timeout_seconds", 0, "at least 1"),
        ("git.timeout_seconds", float("nan"), "finite"),
        ("git_log.max_count", 2.5, "whole number"),
        ("inference.repeat_ratio", 1.5, "at most 1"),
        ("web.user_agent", "", "non-empty"),
        ("web.user_agent", "AutoSE\r\nX-Injected: 1", "one line"),
    ],
)
def test_a_bad_value_is_refused_naming_the_setting(key, value, says):
    with pytest.raises(ConfigurationError, match=says):
        check_setting(key, value)


def test_a_workspace_file_sets_only_what_shapes_the_output():
    own = {"git": {"timeout_seconds": 45}}
    workspace = {"read_file": {"default_max_lines": 400}, "shell": {"max_nesting": 99}}
    values, decided, warnings = read_settings(own, workspace, "ws/.autose/config.yaml")
    assert values == {"git.timeout_seconds": 45, "read_file.default_max_lines": 400}
    assert decided == {"read_file.default_max_lines": 400}
    assert warnings == (
        "settings.shell.max_nesting in ws/.autose/config.yaml is ignored: only your own "
        "config file can change it.",
    )


def test_your_config_file_sets_any_setting(tmp_path):
    path = tmp_path / "mine.yaml"
    path.write_text("settings:\n  shell:\n    max_nesting: 6\n", encoding="utf-8")
    config = load_config(path, workspace_root=tmp_path / "ws")
    assert config.settings == {"shell.max_nesting": 6}
    assert setting("shell.max_nesting", 4) == 6


def test_a_workspace_config_cannot_loosen_the_shell_check(tmp_path):
    workspace = tmp_path / "ws"
    (workspace / ".autose").mkdir(parents=True)
    (workspace / ".autose" / "config.yaml").write_text(
        "settings:\n  shell:\n    max_nesting: 50\n  git_log:\n    max_count: 30\n",
        encoding="utf-8",
    )
    config = load_config(workspace_root=workspace)
    assert setting("shell.max_nesting", 4) == 4
    assert setting("git_log.max_count", 100) == 30
    assert config.settings_from_workspace == {"git_log.max_count": 30}
    assert any("settings.shell.max_nesting" in warning for warning in config.warnings)


def test_a_workspace_config_passed_with_config_is_still_the_workspace_s(tmp_path):
    workspace = tmp_path / "ws"
    (workspace / ".autose").mkdir(parents=True)
    path = workspace / ".autose" / "config.yaml"
    path.write_text("settings:\n  processes:\n    max_running_per_session: 99\n", encoding="utf-8")
    load_config(path, workspace_root=workspace)
    assert setting("processes.max_running_per_session", 8) == 8


def test_the_example_config_lists_every_setting_at_its_default():
    import re

    import yaml

    from logic.config import EXAMPLE_CONFIG

    lines = EXAMPLE_CONFIG.splitlines()
    start = lines.index("# settings:")
    block = [re.sub(r"^# ?", "", line, count=1) for line in lines[start:]]
    block = block[: next(i for i, line in enumerate(block) if not line.startswith(("settings:", "  ")))]
    values, _, _ = read_settings(yaml.safe_load("\n".join(block))["settings"], None, "")
    assert values == {key: spec.default for key, spec in SETTINGS.items()}


def test_the_value_set_reaches_the_tool(tmp_path, workspace):
    from logic.common.tools.filesystem import read_file

    (workspace.root / "long.txt").write_text(
        "".join(f"line {n}\n" for n in range(1, 301)), encoding="utf-8"
    )
    assert "line 151" not in read_file("long.txt", workspace=workspace, max_chars=None)
    configure_settings({"read_file.default_max_lines": 200})
    shown = read_file("long.txt", workspace=workspace, max_chars=None)
    assert "line 200" in shown and "line 201" not in shown

