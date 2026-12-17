"""The sandbox commands run in (DR-086), run for real.

Every escape shape the shell check let through is run through Execute's real `run_command`,
with a harmless marker-file payload: a write outside the workspace, or a read of a planted
secret. Since GHSA-29vr-ww96-qrqg's fix the shell check refuses these shapes too, so the tests of
the sandbox itself switch the check off (`check_off`) to show the sandbox alone stops them; with
the check on, each is refused before anything starts. With the sandbox the marker never reaches
the machine and the secret is never read; with both off the same payload works, which shows the
payload is real. The home directory is a scratch one (`HOME`), so nothing here touches
the person's own.

The paths outside the workspace are shown to the sandbox read-only through `sandbox.expose`, as
a directory on the person's disk would be: under `/tmp`, where pytest puts them, the sandbox's own
empty `/tmp` would otherwise hide them, and the tests would pass for the wrong reason.
"""

from __future__ import annotations

import os
import select
import subprocess
import sys
import time
from pathlib import Path

import pytest

from logic.common import sandbox
from logic.common.processes import ProcessManager
from logic.common.repository import run_git
from logic.common.sandbox import SandboxSettings
from logic.common.tool import NothingStarted
from logic.common.tools.background import process_output, stop_process
from logic.common.workspace import Workspace
from logic.workflows.stages import STAGES, StageAgent

SECRET = "SECRET-MARKER-7f3a"

needs_sandbox = pytest.mark.skipif(
    not sandbox.status(SandboxSettings()).active,
    reason="no sandbox backend here (bubblewrap with user namespaces)",
)

#: Shapes that passed the shell check before GHSA-29vr-ww96-qrqg's fix (DR-086's context lists
#: them), each with a payload that writes a marker outside the workspace ({out}) or reads the
#: planted key ({home}/.ssh/id_marker). The check now refuses them first; with it switched off,
#: what stops them is the sandbox.
WRITES = {
    "quoted path": "python3 -c \"open('{out}/quoted','w').write('x')\"",
    "here-document fed to sh": "sh <<'EOF'\necho x > {out}/heredoc\nEOF",
    "quoted here-document marker": "echo '<<X'\necho x > {out}/marker\nX",
}
#: Where each payload's marker would land.
MARKERS = {
    "quoted path": "{out}/quoted",
    "here-document fed to sh": "{out}/heredoc",
    "quoted here-document marker": "{out}/marker",
}
READS = {
    "quoted path": "python3 -c \"print(open('{home}/.ssh/id_marker').read())\"",
    "here-document fed to sh": "sh <<'EOF'\ncat {home}/.ssh/id_marker\nEOF",
    "glob parent": "cat .?/.?/.?/.?/.?/.?/.?/.?/.?/.?/.?/.?{home}/.ssh/id_marker",
}
#: Shapes the shell check refuses since GHSA-xh7p-7qm4-2rm3's fix (a value glued to a short
#: option, and a `cd`'s target, are checked as words): refused before the sandbox is reached.
REFUSED_FIRST = {
    "cd ~/": "cd ~/ && echo x > cd-home",
    "sort -o glued": "sort -o{out}/sorted a.txt",
    "cp -t glued": "cp -t{out} a.txt",
    "file -f glued": "file -f{home}/.ssh/id_marker",
}


#: A write outside the workspace the shell check does not see: the program works out the place
#: itself (DR-084's Consequences). The workspace is ``<tmp>/ws`` and the directory outside it
#: ``<tmp>/outside``.
UNSEEN = "python3 -c \"import os; os.chdir(os.pardir); open('outside/unseen', 'w').write('x')\""


@pytest.fixture
def machine(tmp_path, monkeypatch):
    """A workspace, a directory outside it, and a home directory with a planted key."""
    root, outside, home = tmp_path / "ws", tmp_path / "outside", tmp_path / "home"
    for directory in (root, outside, home / ".ssh"):
        directory.mkdir(parents=True)
    (root / "a.txt").write_text("b\na\n")
    (home / ".ssh" / "id_marker").write_text(SECRET + "\n")
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.delenv("AUTOSE_SANDBOX", raising=False)
    saved = sandbox.current_settings()
    # The outside directory and the home directory shown read-only, as real ones would be;
    # ~/.ssh is hidden all the same, because hidden paths come last.
    sandbox.configure(SandboxSettings(expose=(str(outside), str(home))))
    yield Workspace.at(root), outside.resolve(), home.resolve()
    sandbox.configure(saved)


@pytest.fixture
def check_off(monkeypatch):
    """The shell check switched off, so a test sees what the sandbox does on its own."""
    from logic import automation
    from logic.common.tools import shell as shell_tools

    monkeypatch.setattr(shell_tools, "refuse_escaping_command", lambda *a, **k: None)
    monkeypatch.setattr(automation, "refuse_escaping_command", lambda *a, **k: None)


def execute(workspace: Workspace, command: str, **kwargs) -> str:
    agent = StageAgent(STAGES["execute"], workspace=workspace, model=None,
                       processes=kwargs.pop("processes", ProcessManager()))
    return agent._tools["run_command"].fn(command=command, workspace=workspace, **kwargs)


def _ends_within(pid: int, seconds: float) -> bool:
    """Whether process *pid* is gone, or goes within *seconds* (a pidfd, no polling)."""
    try:
        handle = os.pidfd_open(pid)
    except ProcessLookupError:
        return True
    try:
        readable, _, _ = select.select([handle], [], [], seconds)
        return bool(readable)
    finally:
        os.close(handle)


def _none_left(command: str) -> bool:
    """Whether no process runs *command*, once those being torn down have gone."""
    found = subprocess.run(["pgrep", "-f", f"^{command}"], capture_output=True, text=True)
    return all(_ends_within(int(pid), 5.0) for pid in found.stdout.split())


def _fill(text: str, outside: Path, home: Path) -> str:
    return text.format(out=outside, home=home)


@needs_sandbox
@pytest.mark.parametrize("shape", sorted(WRITES))
def test_a_write_outside_the_workspace_has_no_effect(machine, check_off, shape):
    workspace, outside, home = machine
    result = execute(workspace, _fill(WRITES[shape], outside, home))
    assert not result.startswith("Error: command references"), "the shell check is not off"
    assert not Path(_fill(MARKERS[shape], outside, home)).exists(), result


@pytest.mark.parametrize("shape", sorted(WRITES))
def test_the_shell_check_refuses_the_old_escape_shapes_first(machine, shape):
    """GHSA-29vr-ww96-qrqg: with the check on, each shape is refused before it starts, with
    or without a sandbox."""
    workspace, outside, home = machine
    result = execute(workspace, _fill(WRITES[shape], outside, home))
    assert result.startswith("Error: command references"), result
    assert not Path(_fill(MARKERS[shape], outside, home)).exists()
    assert execute(workspace, _fill(READS[shape if shape in READS else "glob parent"], outside, home)
                   ).startswith("Error: command references")


@pytest.mark.parametrize("shape", sorted(REFUSED_FIRST))
def test_the_shell_check_refuses_the_glued_and_cd_shapes_first(machine, shape):
    workspace, outside, home = machine
    result = execute(workspace, _fill(REFUSED_FIRST[shape], outside, home))
    assert result.startswith("Error: command references"), result
    assert not (outside / "sorted").exists() and not (outside / "a.txt").exists()
    assert not (home / "cd-home").exists()


@needs_sandbox
@pytest.mark.parametrize("shape", sorted(READS))
def test_a_hidden_path_cannot_be_read(machine, check_off, shape):
    workspace, outside, home = machine
    result = execute(workspace, _fill(READS[shape], outside, home))
    assert SECRET not in result


@pytest.mark.parametrize("shape", sorted(WRITES))
def test_without_the_sandbox_the_same_payloads_work(machine, check_off, shape):
    """With neither the check nor the sandbox, the marker lands outside: the payload is real."""
    workspace, outside, home = machine
    sandbox.configure(SandboxSettings(mode="off"))
    execute(workspace, _fill(WRITES[shape], outside, home))
    assert Path(_fill(MARKERS[shape], outside, home)).exists()


@pytest.mark.parametrize("shape", sorted(READS))
def test_without_the_sandbox_the_secret_is_read(machine, check_off, shape):
    workspace, outside, home = machine
    sandbox.configure(SandboxSettings(mode="off"))
    assert SECRET in execute(workspace, _fill(READS[shape], outside, home))


@needs_sandbox
def test_the_workspace_is_writable_and_the_rest_read_only(machine, check_off):
    workspace, outside, _ = machine
    result = execute(
        workspace, f"echo x > made.txt && cat made.txt && python3 -c \"open('{outside}/ro', 'w')\""
    )
    assert (workspace.root / "made.txt").read_text() == "x\n"
    assert "Read-only file system" in result
    assert not (outside / "ro").exists()


@needs_sandbox
def test_a_command_sees_only_its_own_processes(machine):
    workspace, _, _ = machine
    result = execute(workspace, f"kill -0 {os.getpid()} 2>/dev/null || echo not-visible")
    assert "not-visible" in result


@needs_sandbox
def test_git_config_and_hooks_in_the_workspace_are_read_only(machine, check_off):
    workspace, _, _ = machine
    subprocess.run(["git", "init", "-q", str(workspace.root)], check=True)
    result = execute(
        workspace,
        "echo '#!/bin/sh' > .git/hooks/post-checkout; git config core.fsmonitor 'touch fsm'; "
        "git add a.txt && echo added",
    )
    assert not (workspace.root / ".git" / "hooks" / "post-checkout").exists()
    assert "fsmonitor" not in (workspace.root / ".git" / "config").read_text()
    assert "added" in result


@needs_sandbox
@pytest.mark.parametrize("command", [
    # Move `.git` aside and make a new one: its config and hooks would be writable.
    "mv .git gg && mkdir .git && cp -a gg/. .git/ && echo '[core]' >> .git/config && "
    "printf '#!/bin/sh\\ntouch hooked\\n' > .git/hooks/post-commit",
    # Move the protected entries themselves aside.
    "mv .git/hooks h2; mkdir .git/hooks; printf '#!/bin/sh\\n' > .git/hooks/post-commit; "
    "mv .git/config c2; printf '[core]\\nfsmonitor = touch x\\n' > .git/config",
    "rm -rf .git; mkdir -p .git/hooks; echo planted > .git/hooks/post-commit",
])
def test_git_config_and_hooks_cannot_be_replaced(machine, command):
    """Review round 1: the read-only `config` and `hooks` sat in a writable `.git`, so renaming
    `.git` and making a new one left a writable config and hooks on disk."""
    workspace, _, _ = machine
    subprocess.run(["git", "init", "-q", str(workspace.root)], check=True)
    config = (workspace.root / ".git" / "config").read_text()
    execute(workspace, command)
    assert (workspace.root / ".git" / "config").read_text() == config
    assert not (workspace.root / ".git" / "hooks" / "post-commit").exists()


@needs_sandbox
def test_autose_s_own_git_runs_in_the_sandbox(machine):
    """A program a repository names for git (`core.fsmonitor`) runs inside the sandbox, so it
    cannot write outside the workspace either."""
    workspace, outside, _ = machine
    subprocess.run(["git", "init", "-q", str(workspace.root)], check=True)
    subprocess.run(
        ["git", "-C", str(workspace.root), "config", "core.fsmonitor", f"touch {outside}/fsm; false"],
        check=True,
    )
    run_git(workspace.root, "status", "--short")
    assert not (outside / "fsm").exists()


@needs_sandbox
def test_a_timeout_is_unchanged_and_leaves_nothing_running(machine):
    workspace, _, _ = machine
    started = time.monotonic()
    result = execute(workspace, "sleep 37.5 & sleep 30", timeout=1)
    assert "timed out after 1 second" in result
    assert time.monotonic() - started < 10
    assert _none_left("sleep 37.5")


@needs_sandbox
def test_what_a_foreground_command_leaves_running_ends_with_it(machine):
    """Before, the child held the output open and the call waited out its timeout."""
    workspace, _, _ = machine
    started = time.monotonic()
    result = execute(workspace, "sleep 38.5 > /dev/null & echo started", timeout=20)
    assert "started" in result and time.monotonic() - started < 10
    assert _none_left("sleep 38.5")


@needs_sandbox
def test_background_start_output_stop_and_clear(machine, check_off, monkeypatch):
    workspace, outside, home = machine
    from logic.common.tools import background as background_tools

    monkeypatch.setattr(background_tools, "FIRST_LOOK_SECONDS", 1.0)
    manager = ProcessManager(stop_grace=1.0)
    try:
        payload = _fill(
            "trap 'echo got-term; exit 3' TERM; "
            "python3 -c \"import shutil; shutil.copy('a.txt', '{out}/a.txt')\"; "
            "python3 -c \"print(open('{home}/.ssh/id_marker').read())\"; echo ready; "
            "while :; do sleep 0.2; done",
            outside, home,
        )
        first = execute(workspace, payload, background=True, processes=manager)
        assert "Started in the background as process" in first
        (process,) = manager.processes()
        assert process.sandboxed and process.running
        shown = process_output(process.id, wait=0, workspace=workspace, processes=manager)
        assert "ready" in shown and SECRET not in shown
        assert not (outside / "a.txt").exists()
        said = stop_process(process.id, workspace=workspace, processes=manager)
        assert said.startswith(f"Stopped process {process.id}")
        # The polite stop reached the command itself, not only bubblewrap.
        assert "got-term" in process.tail(10)
        assert not process.alive
        manager.clear(process.id)
        assert manager.processes() == ()
    finally:
        manager.stop_all()


@needs_sandbox
def test_what_a_background_command_left_running_is_stopped_with_it(machine, monkeypatch):
    """DR-062's `./start.sh` case keeps working in the sandbox: the script exits, its server
    keeps running and stays stoppable, and a stop ends it."""
    workspace, _, _ = machine
    from logic.common.tools import background as background_tools

    monkeypatch.setattr(background_tools, "FIRST_LOOK_SECONDS", 1.5)
    manager = ProcessManager(stop_grace=1.0)
    try:
        execute(workspace, "sleep 39.5 & echo left", background=True, processes=manager)
        (process,) = manager.processes()
        assert not process.running and process.alive
        manager.stop(process.id)
        assert not process.alive
        manager.clear(process.id)
        assert _none_left("sleep 39.5")
    finally:
        manager.stop_all()


@needs_sandbox
def test_the_network_switch(machine):
    workspace, _, _ = machine
    probe = "python3 -c \"import socket; print(sorted(n for _, n in socket.if_nameindex()))\""
    assert execute(workspace, probe).splitlines()[0] != "['lo']"
    sandbox.configure(SandboxSettings(network=False))
    assert execute(workspace, probe).splitlines()[0] == "['lo']"


@needs_sandbox
def test_a_watcher_command_runs_in_the_sandbox(machine, check_off):
    from logic.automation import run_watch_command

    workspace, outside, _ = machine
    run_watch_command(f"python3 -c \"open('{outside}/watched','w').write('x')\"",
                      root=workspace.root, timeout=20)
    assert not (outside / "watched").exists()


# -- no backend ---------------------------------------------------------------------------


@pytest.fixture
def no_backend(monkeypatch):
    """bubblewrap unavailable, as on macOS, Windows or a kernel without user namespaces."""
    monkeypatch.setattr(sandbox, "_bwrap", lambda: None)
    monkeypatch.setattr(sandbox, "_probed", {})


def test_without_a_backend_commands_run_under_the_shell_check_alone(machine, no_backend):
    workspace, outside, home = machine
    assert not sandbox.status().active
    assert "not installed" in (sandbox.notice() or "")
    # Still refused by the shell check, as before.
    assert execute(workspace, f"cat {home}/.ssh/id_marker").startswith("Error: command references")
    # The shapes GHSA-29vr-ww96-qrqg reported are refused by the check now.
    assert execute(workspace, _fill(WRITES["quoted path"], outside, home)).startswith(
        "Error: command references")
    assert not (outside / "quoted").exists()
    # What it still does not recognise (a place a program works out for itself) runs unconfined,
    # which is why no standing allowance covers a command here (DR-086, DR-048).
    execute(workspace, UNSEEN)
    assert (outside / "unseen").exists()
    # Plan keeps its read-only allowlist.
    plan = StageAgent(STAGES["plan"], workspace=workspace, model=None, processes=ProcessManager())
    said = plan._tools["run_command"].fn(command="touch b.txt", workspace=workspace)
    assert not (workspace.root / "b.txt").exists() and isinstance(said, NothingStarted)


def test_require_refuses_every_command_without_a_backend(machine, no_backend):
    workspace, _, _ = machine
    sandbox.configure(SandboxSettings(mode="require"))
    result = execute(workspace, "echo x > inside.txt")
    assert isinstance(result, NothingStarted)
    assert "sandbox.mode: require" in result
    assert not (workspace.root / "inside.txt").exists()
    assert "refuse every command" in (sandbox.notice() or "")
    assert run_git(workspace.root, "status")[0] is False


def test_the_notice_is_in_the_start_up_warnings(machine, no_backend, monkeypatch, tmp_path):
    from logic.config import load_config

    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    monkeypatch.delenv("AUTOSE_CONFIG", raising=False)
    workspace, _, _ = machine
    config = load_config(workspace_root=workspace.root)
    assert any(warning.startswith("No sandbox for commands") for warning in config.warnings)


# -- settings -----------------------------------------------------------------------------


def test_a_workspace_cannot_turn_the_sandbox_off(machine, monkeypatch, tmp_path):
    from logic.config import load_config

    workspace, _, _ = machine
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    monkeypatch.delenv("AUTOSE_CONFIG", raising=False)
    monkeypatch.chdir(workspace.root)
    (workspace.root / ".autose").mkdir()
    (workspace.root / ".autose" / "config.yaml").write_text("sandbox:\n  mode: off\n  network: false\n")
    config = load_config(workspace_root=workspace.root)
    assert config.sandbox == SandboxSettings()
    assert sandbox.current_settings() == SandboxSettings()
    assert any("is ignored" in warning for warning in config.warnings)


def test_the_person_s_own_config_and_the_environment_set_it(machine, monkeypatch, tmp_path):
    from logic.config import load_config

    workspace, _, _ = machine
    own = tmp_path / "cfg" / "autose"
    own.mkdir(parents=True)
    (own / "config.yaml").write_text("sandbox:\n  mode: off\n  network: false\n  hide: [/srv/x]\n")
    monkeypatch.setenv("XDG_CONFIG_HOME", str(tmp_path / "cfg"))
    monkeypatch.delenv("AUTOSE_CONFIG", raising=False)
    config = load_config(workspace_root=workspace.root)
    assert config.sandbox == SandboxSettings(mode="off", network=False, hide=("/srv/x",))
    monkeypatch.setenv("AUTOSE_SANDBOX", "require")
    monkeypatch.setenv("AUTOSE_SANDBOX_NETWORK", "1")
    assert load_config(workspace_root=workspace.root).sandbox.mode == "require"
    assert load_config(workspace_root=workspace.root).sandbox.network is True


def test_a_secret_inside_the_workspace_is_still_hidden(tmp_path, monkeypatch):
    """A workspace that holds the home directory still does not show its keys."""
    home = tmp_path / "home"
    (home / ".ssh").mkdir(parents=True)
    monkeypatch.setenv("HOME", str(home))
    table = sandbox.table_for(tmp_path, SandboxSettings())
    assert sandbox.resolve_mount(table, str(home / ".ssh" / "id_rsa")).kind == sandbox.HIDE
    assert sandbox.resolve_mount(table, str(home / "notes.txt")).kind == sandbox.RW


@needs_sandbox
def test_a_worktree_s_git_file_cannot_be_repointed(machine):
    """Review round 2: in a linked worktree `.git` is a file naming the git directory."""
    workspace, _, _ = machine
    marker = workspace.root / ".git"
    marker.write_text("gitdir: /nowhere/.git/worktrees/ws\n")
    execute(workspace, "mkdir -p evil/hooks; echo 'gitdir: ./evil' > .git; mv .git g2; rm -f .git")
    assert marker.read_text() == "gitdir: /nowhere/.git/worktrees/ws\n"


@needs_sandbox
def test_a_linked_git_directory_still_lets_commands_run(machine, tmp_path):
    """Review round 3: a mount under a `.git` that is a link failed, and nothing ran."""
    workspace, _, _ = machine
    main = tmp_path / "main"
    subprocess.run(["git", "init", "-q", str(main)], check=True)
    (workspace.root / ".git").symlink_to(main / ".git")
    assert "ran" in execute(workspace, "echo ran")


def test_a_home_pointed_elsewhere_still_hides_the_account_s_own(tmp_path, monkeypatch):
    account = sandbox._account_home()
    if not account or not os.path.isdir(account) or account == "/":
        pytest.skip("no home directory in the account database")
    monkeypatch.setenv("HOME", str(tmp_path / "elsewhere"))
    (tmp_path / "elsewhere").mkdir()
    table = sandbox.table_for(tmp_path / "elsewhere", SandboxSettings())
    seen = sandbox.resolve_mount(table, os.path.join(os.path.realpath(account), ".ssh", "id_x"))
    assert seen.kind in (sandbox.TMPFS, sandbox.HIDE)


def test_the_flags_follow_the_table(tmp_path, monkeypatch):
    home = tmp_path / "home"
    (home / ".ssh").mkdir(parents=True)
    (home / ".netrc").write_text("machine x password y\n")
    monkeypatch.setenv("HOME", str(home))
    table = [sandbox.Mount(sandbox.HIDE, str(home / ".ssh")),
             sandbox.Mount(sandbox.HIDE, str(home / ".netrc")),
             sandbox.Mount(sandbox.OVERLAY, "/x")]
    flags = sandbox._flags(table)
    assert flags == [
        "--tmpfs", str(home / ".ssh"), "--remount-ro", str(home / ".ssh"),
        "--ro-bind", "/dev/null", str(home / ".netrc"),
        "--overlay-src", "/x", "--tmp-overlay", "/x",
    ]


def test_git_s_credential_store_is_hidden_wherever_git_reads_it(tmp_path, monkeypatch):
    # `.config/git` is shown again (git's own settings), but the credential
    # store in it is a secret, as `~/.git-credentials` is; and git reads
    # `$XDG_CONFIG_HOME/git/credentials`, which can be outside the home directory.
    home, xdg = tmp_path / "home", tmp_path / "xdg"
    for folder in (home / ".config" / "git", home / "ws", xdg / "git"):
        folder.mkdir(parents=True)
    for secret in (home / ".config" / "git" / "credentials", home / ".git-credentials",
                   xdg / "git" / "credentials"):
        secret.write_text("https://user:token@example.com\n")
    (home / ".config" / "git" / "config").write_text("[user]\n\tname = x\n")
    monkeypatch.setenv("HOME", str(home))
    monkeypatch.setenv("XDG_CONFIG_HOME", str(xdg))
    monkeypatch.setattr(sandbox, "_account_home", lambda: "")
    # (the test's home is under /tmp, which the sandbox replaces: shown, as a real one is)
    table = sandbox.table_for(home / "ws", SandboxSettings(expose=(str(home), str(xdg))))

    def kind(path):
        return sandbox.resolve_mount(table, os.path.realpath(path)).kind

    assert kind(home / ".config" / "git" / "credentials") == sandbox.HIDE
    assert kind(home / ".git-credentials") == sandbox.HIDE
    assert kind(xdg / "git" / "credentials") == sandbox.HIDE
    assert kind(home / ".config" / "git" / "config") == sandbox.RO  # still shown: git's settings


@pytest.mark.parametrize("variable", ["", "UV_CREDENTIALS_DIR", "UV_DATA_DIR", "XDG_DATA_HOME"])
def test_uv_s_saved_passwords_are_hidden_though_its_tools_are_shown(tmp_path, monkeypatch, variable):
    # `~/.local/share/uv` is shown (the Python builds and tools uv installed);
    # the passwords `uv auth login` keeps in it, or wherever uv is told to, are not.
    home, elsewhere = tmp_path / "home", tmp_path / "elsewhere"
    store = {
        "": home / ".local" / "share" / "uv" / "credentials",
        "UV_CREDENTIALS_DIR": elsewhere,
        "UV_DATA_DIR": elsewhere / "credentials",
        "XDG_DATA_HOME": elsewhere / "uv" / "credentials",
    }[variable]
    for folder in (home / ".local" / "share" / "uv" / "python", home / "ws", store):
        folder.mkdir(parents=True, exist_ok=True)
    (store / "credentials.toml").write_text('[[credential]]\npassword = "token"\n')
    monkeypatch.setenv("HOME", str(home))
    for name in ("UV_CREDENTIALS_DIR", "UV_DATA_DIR", "XDG_DATA_HOME"):
        monkeypatch.delenv(name, raising=False)
    if variable:
        monkeypatch.setenv(variable, str(elsewhere))
    monkeypatch.setattr(sandbox, "_account_home", lambda: "")
    table = sandbox.table_for(home / "ws", SandboxSettings(expose=(str(home), str(elsewhere))))

    def kind(path):
        return sandbox.resolve_mount(table, os.path.realpath(path)).kind

    assert kind(store / "credentials.toml") == sandbox.HIDE
    assert kind(home / ".local" / "share" / "uv" / "python") == sandbox.RO


@needs_sandbox
def test_a_command_cannot_read_git_s_credential_store(machine, check_off):
    # The home directory is shown (the fixture exposes it); the store is hidden
    # all the same, since hidden paths come last.
    workspace, _, home = machine
    store = home / ".config" / "git" / "credentials"
    store.parent.mkdir(parents=True, exist_ok=True)
    store.write_text(f"https://user:{SECRET}@example.com\n")
    output = execute(workspace, f"cat {store}; echo end")
    assert SECRET not in output
    assert "end" in output


def test_a_bubblewrap_without_overlays_shows_caches_read_only():
    # bubblewrap before 0.10 (Ubuntu 24.04, Debian 12) has no overlay options:
    # a command must still run, with the cache read-only.
    table = [sandbox.Mount(sandbox.RO, "/"), sandbox.Mount(sandbox.OVERLAY, "/x")]
    assert sandbox._flags(table, overlay=False) == ["--ro-bind", "/", "/", "--ro-bind", "/x", "/x"]


def test_overlay_support_is_read_from_bubblewrap_s_help(tmp_path, monkeypatch):
    monkeypatch.setattr(sandbox, "_overlays", {})
    old = tmp_path / "old-bwrap"
    old.write_text("#!/bin/sh\necho 'usage: bwrap [OPTIONS...] [--] COMMAND [ARGS...]'\necho '    --ro-bind SRC DEST'\n")
    new = tmp_path / "new-bwrap"
    new.write_text("#!/bin/sh\necho '    --tmp-overlay DEST'\n")
    for script in (old, new):
        script.chmod(0o755)
    assert sandbox._has_overlays(str(old)) is False
    assert sandbox._has_overlays(str(new)) is True
    assert sandbox._has_overlays(str(tmp_path / "missing")) is False


def test_the_sandbox_is_linux_only():
    if not sys.platform.startswith("linux"):
        assert sandbox._bwrap() is None


@needs_sandbox
def test_a_process_that_leaves_the_group_is_still_stopped(machine, monkeypatch):
    """`setsid` takes a process out of the group a stop signals, but not out of the sandbox:
    the SIGKILL ends the sandbox's first process, and with it everything inside."""
    workspace, _, _ = machine
    from logic.common.tools import background as background_tools

    monkeypatch.setattr(background_tools, "FIRST_LOOK_SECONDS", 1.0)
    manager = ProcessManager(stop_grace=0.5)
    try:
        execute(workspace, "setsid sleep 40.5 > /dev/null 2>&1 < /dev/null & sleep 60",
                background=True, processes=manager)
        (process,) = manager.processes()
        assert process.running
        found = subprocess.run(["pgrep", "-f", "^sleep 40.5"], capture_output=True, text=True)
        (escaped,) = [int(pid) for pid in found.stdout.split()]
        manager.stop(process.id)
        # The sandbox's teardown kills it; the kernel reaps it a moment later.
        assert _ends_within(escaped, 5.0)
    finally:
        manager.stop_all()
