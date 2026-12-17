"""Shell execution handler.

``run_command`` is approval-gated in the shared executor (DR-012); the checks
here are the second, independent layer: they keep an *approved* command from
reaching outside the workspace by way of an absolute path, a parent-directory
traversal, or a ``cd``. Approval answers "should this run at all"; these
checks answer "can it reach past the workspace even so".

The checks read the command as shell words and judge a path by where it
lands, not by how the text looks (DR-084): a word that starts with ``/``,
``~``, ``..`` or follows ``cd`` is resolved, and refused only when it reaches
outside the workspace. A path inside a quoted argument or a program's
here-document (``open('/etc/x')``) is judged the same way, piece by piece;
``print(10 / 2)``, a ``sed`` address and a grep pattern for ``"/api"`` name
nothing outside, so they pass. A here-document fed to a shell, a shell's
``-c`` script and what ``eval`` runs are read as commands of their own, and
a glob part that can match ``..`` (``.?``) counts as ``..``.

**These checks are not a sandbox, and must not be described as one.** They
read the command string, so they catch the mistake a model
actually makes — reaching for ``/etc/...`` or ``~/`` out of habit — and they
do not survive deliberate evasion: a subshell, an expanded variable, or a
base64-decoded path all reach the shell unexamined, and so did shapes nobody
listed (a quoted path, a here-document fed to ``sh``, ``-f/etc/hostname``).
The confinement is the sandbox (DR-086, :mod:`logic.common.sandbox`): where
one is available every command, in the foreground and in the background, runs
inside it, with the workspace the only place it can write. These checks stay
in front of it as a second layer, and are all there is where no sandbox is.

A command meant to keep running — one ending in ``&``, or called with
``background`` — is not run here to completion: it is handed to the session's
process manager and the call returns after a short look at it (DR-062). The
same confinement checks apply to it first, to the command as written.
"""

from __future__ import annotations

import fnmatch
import os
import re
import shlex
import subprocess
from pathlib import Path

from ...errors import WorkspaceEscapeError
from ...limits import describe_limit, duration_limit
from ...settings import setting
from .. import sandbox
from ..environment import child_environment
from ..processes import ProcessManager, background_form
from ..tool import NothingStarted
from ..workspace import Workspace
from .background import start_in_background
from .invisible import invisible_note

__all__ = ["run_command", "refuse_escaping_command", "COMMAND_TIMEOUT_SECONDS"]

#: Wall-clock ceiling for one command, when a repo's config does not set one
#: (DR-021). A hung build must not hang the stage.
#:
#: The one cap DR-030 deliberately leaves in place: while a command is running
#: nothing is checking the cancel token, so an unbounded ``run_command`` is the
#: single place a user cannot stop a run by asking. ``-1`` still turns it off,
#: for a repo whose test suite legitimately takes longer than this.
COMMAND_TIMEOUT_SECONDS = 120.0

#: The longest a command may run when it asks for more itself with a leading
#: ``timeout N`` (DR-085). The model writes ``timeout 300 python run.py`` when
#: it knows a run is slow; stopping that at two minutes threw away the result
#: it had planned to wait for.
COMMAND_MAX_TIMEOUT_SECONDS = 600.0

#: ``timeout 300 cmd``, ``timeout -k 5 2m cmd``, at the start of a command or
#: after ``&&``, ``;``, ``||`` or ``|``.
_OWN_TIMEOUT = re.compile(
    r"(?:^|&&|\|\||;|\|)\s*timeout\s+"
    r"(?:(?:-[ks]|--kill-after|--signal)[ =]?\S+\s+|--?[a-z][\w-]*\s+)*"
    r"(?P<n>\d+(?:\.\d+)?)(?P<unit>[smhd]?)\s"
)
_UNIT_SECONDS = {"": 1, "s": 1, "m": 60, "h": 3600, "d": 86400}


def own_timeout(command: str) -> float | None:
    """The longest ``timeout N`` the command sets for itself, in seconds."""
    found = [
        float(match["n"]) * _UNIT_SECONDS[match["unit"]]
        for match in _OWN_TIMEOUT.finditer(command)
    ]
    return max(found) if found else None

#: ``$HOME``/``${HOME}`` resolves outside the workspace root the way an
#: absolute path does, wherever it appears in the command.
_HOME_VAR = re.compile(r"\$\{?HOME\}?\b")
#: An option or assignment whose value is checked as a word of its own:
#: ``--file=/etc/passwd``, ``OUT=../x``.
_ASSIGNMENT = re.compile(r"\A-{0,2}[A-Za-z_][\w.-]*=(?P<value>.*)\Z", re.DOTALL)


def run_command(
    command: str,
    cwd: str = ".",
    background: bool | str = False,
    *,
    workspace: Workspace,
    timeout: float | None = COMMAND_TIMEOUT_SECONDS,
    processes: ProcessManager | None = None,
) -> str:
    """Run *command* inside the workspace and return combined output plus exit code.

    A *timeout* of ``-1``, ``0`` or ``None`` waits as long as the command takes
    (DR-030); ``subprocess`` reads that as ``None`` too, so the two agree.

    A command ending in ``&`` (``nohup`` optional), or any command with
    *background* set, starts through *processes* instead and returns at once
    with its first output (DR-062). Without a manager to hold it, it is
    refused: run to completion, it would hang until the timeout and then be
    left running with nobody able to see or stop it.
    """
    if not isinstance(command, str) or not isinstance(cwd, str):
        # Checked before anything starts, so the agent loop knows none did
        # (DR-070, #121); a `null` cwd is a common slip.
        return NothingStarted(
            "Error: invalid arguments for tool 'run_command': command and cwd "
            "must be text (leave cwd out to run in the workspace root)."
        )
    if "\x00" in command:
        # `subprocess` would refuse it before starting the shell; say so here,
        # where nothing has started (#121).
        return NothingStarted("Error: could not run command: embedded null byte")
    # Anything raised before a process starts (a path too long, holding a NUL
    # byte, or in a symlink loop) is a refusal too: nothing ran (#121).
    try:
        limit = duration_limit(timeout)
        asked = own_timeout(command)
        if limit is not None and asked is not None and asked > limit:
            # A little past its own limit, so `timeout` ends it and reports.
            limit = min(
                asked + 5,
                setting("shell.max_timeout_seconds", COMMAND_MAX_TIMEOUT_SECONDS),
            )
        moved = ""
        try:
            resolved_cwd = workspace.resolve(cwd)
        except WorkspaceEscapeError as exc:
            if not _misremembered_root(cwd, workspace.root):
                return NothingStarted(f"Error: {exc}")
            resolved_cwd = workspace.root
            moved = f"(Ran in the workspace root: {cwd} is not a path here; leave cwd out.)\n"
        refusal = refuse_escaping_command(command, root=workspace.root, cwd=resolved_cwd)
        # Refusals before anything starts say so by their type, so the agent loop
        # knows no command ran (DR-070, #121).
        if refusal:
            return NothingStarted(refusal)
        # `sandbox.mode: require` with no sandbox here: nothing runs (DR-086).
        unconfined = sandbox.refusal()
        if unconfined:
            return NothingStarted(unconfined)
        if not resolved_cwd.is_dir():
            return NothingStarted(f"Error: working directory not found: {cwd}")
    except (OSError, ValueError, RuntimeError) as exc:
        # RuntimeError: a symlink loop in `cwd`, as Python 3.11 and 3.12 report it.
        return NothingStarted(f"Error: tool 'run_command' failed: {exc}")

    kept_running = background_form(command)
    if kept_running is not None or _wanted(background):
        if processes is None:
            return NothingStarted(
                "Error: this run cannot keep a command running in the background. "
                "Run it without the trailing '&' so it finishes on its own."
            )
        started = start_in_background(
            kept_running or command.strip(),
            processes=processes,
            cwd=resolved_cwd,
            shown_cwd="." if moved else cwd,
            root=workspace.root,
        )
        # Said here too, or a model that keeps sending the wrong cwd with
        # background=true is never told (DR-085, #74).
        if isinstance(started, NothingStarted):
            return started
        # Its first output is output too: noted as the foreground's is (#71).
        result = moved + started
        return result + invisible_note(result)

    # In the sandbox when there is one (DR-086); as before when there is not.
    boxed = sandbox.shell(command, root=workspace.root, cwd=resolved_cwd)
    try:
        completed = subprocess.run(  # noqa: S603 - shell is the point of this tool
            boxed or command,
            shell=boxed is None,
            cwd=resolved_cwd,
            capture_output=True,
            # As background processes do: the command never reads the
            # terminal AutoSE runs in, and output that is not UTF-8 (a binary
            # file, another encoding) is shown, not a crash (DR-084).
            stdin=subprocess.DEVNULL,
            text=True,
            encoding="utf-8",
            errors="replace",
            timeout=limit,
            # AutoSE's own settings are for AutoSE: a test suite run from here
            # must read its own configuration, not the shell AutoSE started in
            # (DR-073).
            env=child_environment(),
            # Sandboxed, in a session of its own: no controlling terminal to
            # type into, and a timeout's kill of bubblewrap ends everything
            # inside with it.
            start_new_session=boxed is not None,
        )
    except subprocess.TimeoutExpired:
        return (
            f"Error: command timed out after {describe_limit(limit, 'seconds')} "
            "and was stopped. A command that takes longer (a full test suite, "
            "an evaluation script) must run in the background: run it again "
            "with background=true, then wait for its result with process_output."
        )
    except (OSError, UnicodeEncodeError) as exc:
        # Raised before the shell starts: the OS would not fork or exec it, or
        # the command does not encode (a lone surrogate). `communicate` reads
        # with errors="replace" and stdin is closed, so neither comes after.
        # Any other error here, such as a timeout `communicate` cannot use,
        # may come after the shell started, so it counts as started.
        return NothingStarted(f"Error: could not run command: {exc}")

    parts: list[str] = []
    if completed.stdout:
        parts.append(completed.stdout)
    if completed.stderr:
        parts.append("STDERR:\n" + completed.stderr)
    parts.append(f"Exit code: {completed.returncode}")
    if moved:
        parts.insert(0, moved.strip())
    if completed.returncode == 127 and (tool := _tool_typed_as_command(command)):
        parts.append(f"{tool} is one of your tools, not a shell command: call the {tool} tool itself.")
    # The note reads the whole result, error output included, so its line
    # number is a line of what the model is shown (DR-085, #71). Only ASCII
    # whitespace is trimmed: a no-break or thin space the output starts with
    # is kept, and noted.
    shown = "\n".join(parts).strip(" \t\r\n\f\v")
    return shown + invisible_note(shown)


# The other tools a model can be given (tests/test_processes.py keeps this in
# step with the catalogue). A small model sometimes types one as a command.
TOOL_NAMES_NOT_COMMANDS = frozenset(
    {
        "read_file", "list_files", "search_files", "find_files", "write_file", "edit_file",
        "git_status", "git_diff", "git_log", "process_output", "stop_process",
        "web_search", "fetch_url",
    }
)


#: Programs whose only job is to change files, and git subcommands that do.
_WRITING_PROGRAMS = frozenset(
    {"cp", "mv", "rm", "rmdir", "mkdir", "touch", "tee", "patch", "truncate", "ln", "dd"}
)
_WRITING_GIT = frozenset(
    {"add", "am", "apply", "checkout", "cherry-pick", "clean", "commit", "merge",
     "mv", "pull", "rebase", "reset", "restore", "revert", "rm", "stash", "switch"}
)
_COMMAND_BREAKS = frozenset({";", "&", "&&", "|", "||", "(", ")", "\n"})
_REDIRECTS = frozenset({">", ">>", ">|", "&>", "&>>"})


def changes_files(command: str) -> str | None:
    """The part of *command* that writes to a file, or None (DR-085).

    For stages that only read (Plan, Design): output redirected to a file,
    `sed -i`, and programs or git subcommands that exist to change files.
    A script that writes from inside Python is not seen; writing that script
    to a file first is.
    """
    words = _words(command)
    for index, word in enumerate(words):
        if word in _REDIRECTS:
            target = words[index + 1] if index + 1 < len(words) else ""
            if target not in ("/dev/null", "") and not target.startswith("&"):
                return f"{word} {target}"
    start = True
    for index, word in enumerate(words):
        if word in _COMMAND_BREAKS:
            start = True
            continue
        if not start or _ASSIGNMENT.match(word):
            continue
        start = False
        name = Path(word).name
        rest = words[index + 1 : index + 4]
        if name in _WRITING_PROGRAMS:
            return name
        if name in ("sed", "perl") and any(w.startswith("-i") for w in rest):
            return f"{name} -i"
        if name == "git":
            sub = next((w for w in rest if not w.startswith("-")), "")
            if sub in _WRITING_GIT:
                return f"git {sub}"
    return None


#: What Plan and Design may run (DR-008, DR-085, #59): programs that only read,
#: each checked for the options that would make it write or run something
#: else. Everything not named here is refused; `rg` is left out because `grep`
#: does the same searches with no option that runs anything. `git status` and `git diff` are
#: left out because they may rewrite `.git/index`; the `git_status` and
#: `git_diff` tools run them without that.
READ_ONLY_PROGRAMS = frozenset(
    {"ls", "cat", "head", "tail", "wc", "grep", "find", "git", "python", "python3",
     "pwd", "tree", "file", "stat"}
)
READ_ONLY_GIT = frozenset({"log", "show", "ls-files", "grep"})
#: `find` actions that delete, write a file, or run a program.
_FIND_WRITES = frozenset(
    {"-exec", "-execdir", "-ok", "-okdir", "-delete", "-fprint", "-fprint0", "-fprintf", "-fls",
     "-files0-from"}
)
#: Options, by their start, that make an allowed program write or run another
#: one, or read its list of names or patterns from another file, which the
#: reading check can't see.
_OPTIONS_THAT_WRITE = {
    "git": ("--output", "--ext-diff", "--open-files-in-pager", "--exec", "--show-signature",
            "--format", "--pretty", "--oneline", "--help", "--remerge-diff", "--diff-merges",
            "--dd", "--file", "--exclude-from"),
    "tree": ("--output", "--fromfile", "--gitfile"),
    "file": ("--compile", "--uncompress", "--preserve-date", "--files-from"),
    "grep": ("--file", "--exclude-from"),
    "wc": ("--files0-from",),
}
#: Short options, by letter, that do the same: `tree -o FILE` and `-R` write
#: files, `file -C` writes a compiled magic file, `file -z`/`-Z` may run a
#: decompressor, `file -p` sets access times back (a write), `git grep -O`
#: runs a pager; `grep -f`, `file -f`, `git grep -f` and `git ls-files -X`
#: read their list from another file.
_SHORT_OPTIONS_THAT_WRITE = {"tree": "oR", "file": "CzZpf", "git": "OfX", "grep": "f"}
#: Characters the shell gives a meaning outside quotes, other than the
#: separators handled below: redirection, substitution, globbing, subshells.
_UNQUOTED_REFUSED = {
    ">": "a redirection", "<": "a redirection", "`": "a substitution", "$": "a substitution",
    "*": "a wildcard", "?": "a wildcard", "[": "a wildcard", "]": "a wildcard",
    "{": "braces", "}": "braces", "(": "a subshell", ")": "a subshell",
    "\\": "a backslash", "~": "a home path", "#": "a comment", "!": "a history mark",
    "\n": "more than one line", "\r": "more than one line",
}


def _read_only_segments(command: str) -> list[list[str]] | str:
    """*command*'s simple commands as words, or why it cannot be read safely.

    Only `|`, `||`, `&&` and `;` may join commands; quotes are honoured, and
    anything else the shell would expand or redirect is refused rather than
    interpreted (#59).
    """
    segments: list[list[str]] = [[]]
    word: str | None = None
    i, n = 0, len(command)

    def end_word() -> None:
        nonlocal word
        if word is not None:
            segments[-1].append(word)
            word = None

    while i < n:
        c = command[i]
        if c == "'":
            j = command.find("'", i + 1)
            if j < 0:
                return "an unclosed quote"
            word = (word or "") + command[i + 1 : j]
            i = j + 1
        elif c == '"':
            j = i + 1
            while j < n and command[j] != '"':
                if command[j] in "$`\\":
                    return "a substitution or backslash inside double quotes"
                j += 1
            if j >= n:
                return "an unclosed quote"
            word = (word or "") + command[i + 1 : j]
            i = j + 1
        elif c in " \t":
            end_word()
            i += 1
        elif c in "|;&":
            end_word()
            if c == "&" and command[i : i + 2] != "&&":
                return "running in the background (&)"
            i += 2 if command[i : i + 2] in ("||", "&&") else 1
            segments.append([])
        elif c in _UNQUOTED_REFUSED:
            return _UNQUOTED_REFUSED[c]
        else:
            word = (word or "") + c
            i += 1
    end_word()
    if any(not segment for segment in segments):
        return "an empty command"
    return segments


def _segment_refusal(words: list[str]) -> str | None:
    """Why one simple command is not read-only, or None."""
    name, args = words[0], words[1:]
    if name not in READ_ONLY_PROGRAMS:
        return f"{name} is not on the read-only list"
    if name in ("python", "python3"):
        return None if args in (["--version"], ["-V"]) else f"{name} may run only as --version"
    if name == "git" and (not args or args[0] not in READ_ONLY_GIT):
        sub = args[0] if args else ""
        return f"git {sub} is not on the read-only list" if sub else "git is not on the read-only list"
    if name == "find":
        for arg in args:
            if arg in _FIND_WRITES:
                return f"find {arg}"
    for arg in args:
        # `git` and getopt_long programs accept an unambiguous prefix of a long
        # option (`--outp=f` is `--output=f`), so a prefix counts too.
        option = arg.split("=", 1)[0]
        # Git's format options can run another program, so git takes no
        # format option and no `%` at all.
        if any(
            arg.startswith(bad) or (len(option) > 2 and bad.startswith(option))
            for bad in _OPTIONS_THAT_WRITE.get(name, ())
        ) or (name == "git" and "%" in arg):
            return f"{name} {arg}"
        letters = _SHORT_OPTIONS_THAT_WRITE.get(name, "")
        if (letters and arg.startswith("-") and not arg.startswith("--")
                and any(letter in arg[1:] for letter in letters)):
            return f"{name} {arg}"
    return None


def read_only_refusal(command: str) -> str | None:
    """Why *command* may not run in a stage that only reads, or None (#59).

    Plan and Design may run only programs on :data:`READ_ONLY_PROGRAMS`, joined
    by `|`, `||`, `&&` or `;`, with no option that writes and nothing the
    shell would redirect, substitute or expand. When in doubt it refuses.
    """
    segments = _read_only_segments(command)
    if isinstance(segments, str):
        return segments
    for words in segments:
        why = _segment_refusal(words)
        if why:
            return why
    return None


def _misremembered_root(cwd: str, root: Path) -> bool:
    """Whether *cwd* is an absolute path that ends in the workspace's own name.

    A small model that saw the workspace's absolute path early in a long run
    writes it back later with a wrong middle (".../pro-ab/run-ab/runs/.../ws"
    for ".../pro-ab/runs/.../ws") and sends it again on every refusal. It
    means the workspace (DR-085).
    """
    path = Path(cwd)
    return path.is_absolute() and path.name == root.name and path != root


def _tool_typed_as_command(command: str) -> str | None:
    """The tool name *command* starts with, when it starts with one (DR-085)."""
    first = command.strip().split(maxsplit=1)
    return first[0] if first and first[0] in TOOL_NAMES_NOT_COMMANDS else None


def _wanted(flag: bool | str) -> bool:
    """Whether a model-supplied boolean says yes; models send ``"true"`` too."""
    if isinstance(flag, str):
        return flag.strip().lower() in {"true", "yes", "1"}
    return bool(flag)


def refuse_escaping_command(
    command: str, *, root: Path | None = None, cwd: Path | None = None
) -> str | None:
    """Why *command* reaches outside the workspace, or ``None`` if it does not.

    *root* is the workspace root and *cwd* the directory the command runs in
    (the root when not given). Without a root, every absolute path that names
    something on this machine counts as outside.

    Public so the one other place AutoSE runs a shell command — a watcher the
    user defined (DR-047) — applies the same confinement rather than a copy.
    """
    return _refuse_command(command, root, cwd or root, 0)


def _refuse_command(
    command: str, root: Path | None, base: Path | None, depth: int
) -> str | None:
    """`refuse_escaping_command` for *command*, run *depth* shells deep."""
    if depth > setting("shell.max_nesting", _MAX_DEPTH):
        return _NESTED_REFUSAL
    text, bodies = _split_heredocs(command)
    if _HOME_VAR.search(text):
        return _HOME_REFUSAL
    words = _shell_words(text)
    # Every word is checked, a `cd`'s target too: the `cd` check below judges
    # where it goes, and a target that lands inside is no outside path either.
    for word in words:
        for candidate in _candidates(word):
            refusal = _refuse_word(candidate, root, base)
            if refusal:
                return refusal
        refusal = _refuse_inner_text(word, root, base) or _refuse_handed_strings(
            word, root, base, depth
        )
        if refusal:
            return refusal
    for index, word in enumerate(words):
        if word != "cd":
            continue
        target = _cd_target(words[index + 1 :])
        if (
            not target
            or target == "-"
            or target.startswith("~")
            or not _lands_inside(_resolve(_as_parents(target), base), root)
        ):
            return (
                "Error: command changes to a directory outside the workspace; "
                "use the 'cwd' argument or a path inside the workspace instead."
            )
    for script in _scripts_run_by_a_shell(words):
        refusal = _refuse_command(script, root, base, depth + 1)
        if refusal:
            return refusal
    runs_a_shell = _runs_a_shell(words) or _git_runs_a_shell(words)
    if runs_a_shell:
        # Text a shell in the command may be handed (`echo 'cd ~' | sh`) is
        # read as commands too.
        for word in words:
            if word not in _OPERATORS and any(c in word for c in " \t\n;&|"):
                refusal = _refuse_command(_unmask(word), root, base, depth + 1)
                if refusal:
                    return refusal
    # A pipe, or a process substitution (`> >(xargs cat)`), hands the output on.
    piped = any(word in ("|", "|&") or (word.endswith("(") and not word.strip("<>(")) for word in words)
    for program, body in bodies:
        # A body is shell when a shell in the same command can run it: fed to
        # `sh`, piped into one, or written to a file one runs. What `cat` or
        # `tee` only writes is data, unless their output is piped on; what
        # any other program reads (Python, Node) is read as quoted text is.
        if runs_a_shell:
            refusal = _refuse_command(body, root, base, depth + 1)
        elif Path(program).name in _WRITES_ITS_INPUT and not piped:
            continue
        else:
            refusal = _refuse_inner_text(
                _mask_quoted_globs(body), root, base, word=False
            ) or _refuse_handed_strings(body, root, base, depth)
        if refusal:
            return refusal
    return None


_HOME_REFUSAL = (
    "Error: command references the home directory. "
    "Use paths relative to the workspace root."
)
_NESTED_REFUSAL = (
    "Error: command runs shells nested too deeply to check. "
    "Run the inner command directly."
)
#: How many shells deep (`sh -c`, `eval`, a here-document fed to `sh`) a
#: command is read before it is refused rather than read further.
_MAX_DEPTH = 4

#: Shell operators split into words of their own, so `cat</etc/passwd` and
#: `ls;cd ..` are read as the separate commands a shell would run.
_OPERATORS = frozenset({";", "&", "&&", "|", "||", "(", ")", "<", ">", ">>", "<<", "\n"})

#: Programs that run their input, or a `-c` argument, as shell commands. `.`
#: counts too, but only where a command starts: elsewhere it is the current
#: directory.
_SHELLS = frozenset(
    {"sh", "bash", "rbash", "dash", "zsh", "ksh", "ksh93", "mksh", "lksh", "oksh", "pdksh",
     "posh", "yash", "ash", "fish", "csh", "tcsh", "busybox", "nu", "elvish", "xonsh", "pwsh",
     "powershell", "eval", "source"}
)
#: Programs that only copy a here-document's body to their output or a file.
_WRITES_ITS_INPUT = frozenset({"cat", "tee"})
#: A shell's option bundle that takes the script from the next word: `-c`, `-ec`, `-xc`.
_SCRIPT_OPTION = re.compile(r"\A-[A-Za-z]*c[A-Za-z]*\Z")
#: Text that can hide a here-document marker from a reader that follows only
#: quotes: a command or arithmetic substitution, a parameter expansion, an
#: arithmetic or test command. Where one appears, no body is set aside.
_NESTED_SYNTAX = ("$(", "`", "((", "[[", "${", "$[")
#: More here-documents than this in one command and none is set aside.
_MAX_HEREDOCS = 32


def _is_shell(word: str) -> bool:
    return Path(word).name in _SHELLS


#: Signs that program text hands a string to a shell: `os.system(…)`,
#: `subprocess` (with `shell=True` or not), `popen`, Node's `child_process`,
#: `exec(…)`, Perl and Ruby backticks.
_SHELL_HANDOFF = re.compile(
    r"\bsystem\b|popen|subprocess|shell\s*=\s*True|child_process|exec\w*\b|spawn|`"
    r"|\bqx\b|%x|Open3|readpipe|shell_exec|passthru|proc_open"
    r"|[\"']\s*\||\|\s*[\"']"
    r"|(?<![\w.-])(?:"
    + "|".join(sorted(_SHELLS - {"eval", "source"}, key=len, reverse=True))
    + r")(?![\w.-])"
)
#: Where program text is split into the commands a shell might be handed:
#: at every character that is not part of a word, a path, a variable or a
#: glob (`*?[]{},!` stay, so `.*` and `.{.,x}` reach the check whole), so
#: no quoting form (`q{…}`, `qx#…#`, `%q:…:`) or call without parentheses
#: hides a command.
_PROGRAM_TEXT_BREAKS = re.compile(r"[^\w\s./~$*?\[\]{},!-]")
#: A string literal in program text: triple-quoted (across lines), single- or
#: double-quoted (on one line, so an apostrophe in a comment pairs with
#: nothing), or in backticks (Perl, Ruby, a JavaScript template).
_STRING_LITERAL = re.compile(
    r"'''(.*?)'''|\"\"\"(.*?)\"\"\"|'((?:[^'\\\n]|\\.)*)'|\"((?:[^\"\\\n]|\\.)*)\""
    r"|`((?:[^`\\]|\\.)*)`",
    re.DOTALL,
)
#: Perl's and Ruby's `q`, `qq`, `qx`, `%q`, `%Q`, `%x` quoting, with any delimiter.
_QX = re.compile(r"(?:\bq[qx]?|%[xqQ])\s*([^\w\s])")
_CLOSING = {"{": "}", "(": ")", "[": "]", "<": ">"}


def _handed_literals(text: str):
    """The strings in program text a shell may be handed."""
    for match in _STRING_LITERAL.finditer(text):
        yield next(group for group in match.groups() if group is not None)
    for match in _QX.finditer(text):
        opening = match.group(1)
        closing = _CLOSING.get(opening, opening)
        end = text.find(closing, match.end())
        yield text[match.end() : len(text) if end < 0 else end]


def _refuse_handed_strings(
    text: str, root: Path | None, base: Path | None, depth: int
) -> str | None:
    """Why a string a program may hand to a shell reaches outside, or None.

    Where program text shows a hand-off to a shell (:data:`_SHELL_HANDOFF`),
    each of its string literals is read as a command, with its glob
    characters as the shell will see them (`os.system('ls .*')`), and so is
    the whole text split at every character that is not part of a word, a
    path or a variable, so no quoting form (`system q{cd /}`, `qx#…#`) hides
    a command. Literals
    are read as written: a string the program builds (`'/et' + 'c'`,
    `'\\x2f'`) is not followed, as DR-084 leaves string building out.
    """
    if not _SHELL_HANDOFF.search(_unmask(text)) or not _PROGRAM_TEXT_BREAKS.search(_unmask(text)):
        return None  # no hand-off, or nothing quoted or bracketed to hand
    plain = _unmask(text)
    for literal in _handed_literals(plain):
        refusal = _refuse_command(literal, root, base, depth + 1)
        if refusal:
            return refusal
    return _refuse_command(_PROGRAM_TEXT_BREAKS.sub("\n", plain), root, base, depth + 1)


def _git_runs_a_shell(words: list[str]) -> bool:
    """Whether the command runs git, or sets one of git's variables: git runs
    many values through a shell (`alias.x=!…`, `core.pager`, `GIT_EDITOR`,
    `submodule foreach`, `rebase --exec`, `filter-branch`)."""
    return any(
        word == "git" or word.endswith("/git") or word.startswith("GIT_") for word in words
    )


def _runs_a_shell(words: list[str]) -> bool:
    """Whether a shell is among *words*, or `.` runs a file.

    `.` counts where a command name goes: at the start, after an operator or
    a reserved word that starts a command, or after an assignment,
    `command`, `builtin`, `exec` or a redirection there
    (`2>/dev/null . /dev/stdin`). Anywhere else (`grep -rn x . src/`) it is
    the current directory.
    """
    start = True
    skip_target = False
    wrapped = False
    for word in words:
        if _is_shell(word) or (word == "." and start):
            return True
        if skip_target:
            skip_target = False
            continue  # a redirection's target: the command name may still follow
        if start and word.isascii() and word.isdigit():
            continue  # a file descriptor before its redirection (`2` of `2>/dev/null`)
        if start and _is_redirection(word):
            skip_target = True
            continue
        if wrapped and word.startswith("-"):
            continue  # an option of `command`, `builtin` or `exec` (`command -p`, `--`)
        wrapped = start and word in ("command", "builtin", "exec")
        start = (
            word in _COMMAND_STARTS
            or word in _RESERVED_STARTS
            or (start and word in ("command", "builtin", "exec"))
            or (start and bool(_ASSIGNMENT.match(word)) and not word.startswith("-"))
        )
    return False


def _is_redirection(word: str) -> bool:
    """A redirection operator: `>`, `>>`, `2>`, `<`, `<<<`, `>&`, `<&`, `&>`, `<>`."""
    return (
        word in _REDIRECTS
        or word in ("<", "<<", "<<<")
        or word.endswith((">", "<"))
        or (bool(word) and not word.strip("<>&|") and ("<" in word or ">" in word))
    )


#: Reserved words after which a command name follows.
_RESERVED_STARTS = frozenset({"then", "do", "else", "elif", "if", "while", "until", "!", "{", "time"})


def _scripts_run_by_a_shell(words: list[str]) -> list[str]:
    """The `-c` script, or what `eval` runs, of the first shell in each simple command.

    One shell per command is enough (`sh sh -c x` runs the file `sh`; `eval
    eval 'cd'` runs `eval cd`, read in turn), and keeps the scan linear.
    """
    scripts: list[str] = []
    index = 0
    while index < len(words):
        end = index
        while end < len(words) and words[end] not in _OPERATORS:
            end += 1
        command = words[index:end]
        first = next((at for at, word in enumerate(command) if _is_shell(word)), None)
        if first is not None:
            rest = command[first + 1 :]
            # Unmasked: the inner shell expands what the outer one quoted.
            if Path(command[first]).name == "eval":
                if rest:
                    scripts.append(_unmask(" ".join(rest)))
            else:
                for position, option in enumerate(rest[:-1]):
                    if _SCRIPT_OPTION.match(option):
                        scripts.append(_unmask(rest[position + 1]))
                        break
        index = end + 1
    return scripts


#: The operators after which a new command starts (a redirection is followed
#: by a file name, not a command).
_COMMAND_STARTS = frozenset({";", "&", "&&", "|", "||", "(", ")", "\n"})


def _cd_target(rest: list[str]) -> str:
    """The directory `cd` goes to, after its options; "" when it goes home."""
    index = 0
    while index < len(rest) and rest[index].startswith("-") and rest[index] != "-":
        index += 1  # -P, -L, -e, -@, and `--`
    target = rest[index] if index < len(rest) else ""
    return "" if target in _OPERATORS else target


def _split_heredocs(command: str) -> tuple[str, list[tuple[str, str]]]:
    """*command* with its here-document bodies taken out, and each body with its program.

    Read as the shell reads it: a `<<` inside quotes, a comment or a
    here-string (`<<<`) starts no here-document, and the delimiter is the
    next word with its quotes removed. Where the command holds syntax that
    can hide a marker from this reading (:data:`_NESTED_SYNTAX`), nothing is
    taken out, so every line is read as shell words.
    """
    if any(mark in command for mark in _NESTED_SYNTAX):
        return command, []
    kept: list[str] = []
    found: list[tuple[int, str]] = []
    pending: list[tuple[str, bool, int]] = []
    index, length = 0, len(command)
    quote = ""
    word_start = True
    while index < length:
        char = command[index]
        if quote:
            kept.append(char)
            index += 1
            if quote != "'" and char == "\\" and index < length:
                kept.append(command[index])  # `\"` in "…", `\'` in $'…'
                index += 1
            elif char == quote[-1]:
                quote = ""
            continue
        if char == "\\" and index + 1 < length:
            # A backslash-newline joins the lines: the word goes on as it was.
            if command[index + 1] != "\n":
                word_start = False
            kept.append(command[index : index + 2])
            index += 2
            continue
        if char in "'\"":
            ansi = char == "'" and index > 0 and command[index - 1] == "$"
            quote = "$'" if ansi else char
            kept.append(char)
            index += 1
            word_start = False
            continue
        if char == "#" and word_start:
            end = command.find("\n", index)
            end = length if end < 0 else end
            kept.append(command[index:end])
            index = end
            continue
        if command.startswith("<<<", index):
            kept.append("<<<")
            index += 3
            word_start = True
            continue
        if command.startswith("<<", index):
            start = index + 2
            strip_tabs = command.startswith("-", start)
            if strip_tabs:
                start += 1
            while start < length and command[start] in " \t":
                start += 1
            delimiter, end = _delimiter(command, start)
            if delimiter is None:
                kept.append("<<")
                index += 2
                word_start = True
                continue
            if len(found) + len(pending) >= setting("shell.max_heredocs", _MAX_HEREDOCS):
                return command, []
            pending.append((delimiter, strip_tabs, sum(map(len, kept))))
            kept.append(command[index:end])
            index = end
            word_start = False
            continue
        if char == "\n":
            kept.append(char)
            index += 1
            word_start = True
            for delimiter, strip_tabs, offset in pending:
                lines: list[str] = []
                while index < length:
                    end = command.find("\n", index)
                    line = command[index : length if end < 0 else end]
                    index = length if end < 0 else end + 1
                    if (line.lstrip("\t") if strip_tabs else line) == delimiter:
                        break
                    lines.append(line)
                found.append((offset, "\n".join(lines)))
            pending = []
            continue
        word_start = char in " \t;&|()<>"
        kept.append(char)
        index += 1
    text = "".join(kept)
    return text, [(_heredoc_program(text, offset), body) for offset, body in found]


def _heredoc_program(text: str, offset: int) -> str:
    """The program of the simple command whose `<<` starts at *offset* in *text*."""
    start = max(text.rfind(mark, 0, offset) for mark in "\n;&|()") + 1
    ends = [end for mark in "\n;&|()" if (end := text.find(mark, offset)) >= 0]
    words = _shell_words(text[start : min(ends, default=len(text))])
    index = 0
    while index < len(words):
        word = words[index]
        if word in _OPERATORS or word in _REDIRECTS:
            index += 2  # a redirection and its target or delimiter
        elif word.startswith(("<", ">")) or (_ASSIGNMENT.match(word) and not word.startswith("-")):
            index += 1
        else:
            return word
    return ""


def _delimiter(command: str, index: int) -> tuple[str | None, int]:
    """The here-document delimiter word at *index*, quotes removed, and its end.

    None for a word this reader does not take apart exactly as every shell
    would (one with a backslash, `$` or a backtick): its lines are then read
    as shell words, which can only refuse more.
    """
    parts: list[str] = []
    length = len(command)
    while index < length and command[index] not in " \t\n;&|<>()":
        char = command[index]
        if char in "\\$`":
            return None, index
        if char in "'\"":
            end = command.find(char, index + 1)
            if end < 0 or (char == '"' and any(c in command[index + 1 : end] for c in "\\$`")):
                return None, index
            parts.append(command[index + 1 : end])
            index = end + 1
        else:
            parts.append(char)
            index += 1
    delimiter = "".join(parts)
    return (delimiter or None), index


def _strip_heredocs(command: str) -> str:
    """*command* with every here-document's body removed (see `_split_heredocs`)."""
    return _split_heredocs(command)[0]


def _words(command: str) -> list[str]:
    """*command* as shell words, here-document bodies removed."""
    return _shell_words(_strip_heredocs(command))


def _shell_words(text: str) -> list[str]:
    """*text* as shell words, quotes removed.

    A newline outside quotes ends a command as `;` does, so it is a word of
    its own: `cd` on one line and `cat .bashrc` on the next is a `cd` home.
    A backslash before a newline joins the lines, as the shell does. If the
    quotes do not balance (an apostrophe in a comment), the text is read
    twice, with its quotes as spaces (`-f"/etc/x"` is `-f` and a path) and
    with them removed (`"/e"tc/x` is `/etc/x`), and the words of both
    readings are checked; operators still split both.
    """
    text = _mask_quoted_globs(_join_continuations(text))
    try:
        words = _lex(_without_trailing_backslash(text))
    except ValueError:
        words = [
            *_lex_loosely(re.sub(r"['\"]", " ", text)),
            ";",
            *_lex_loosely(re.sub(r"['\"]", "", text)),
        ]
    # `shlex` joins a run of punctuation (`&&` and a newline) into one word;
    # each newline in a run of operators is a word of its own.
    return [
        part
        for word in words
        for part in (
            re.split(r"(\n)", word) if "\n" in word and not word.strip("();<>|&\n") else [word]
        )
        if part
    ]


def _join_continuations(text: str) -> str:
    """*text* with each backslash-newline the shell reads as a line continuation removed.

    Only an unescaped backslash outside single quotes continues a line:
    `x\\\\` before a newline is an escaped backslash, and the newline ends the
    command.
    """
    out: list[str] = []
    quote = ""
    index, length = 0, len(text)
    while index < length:
        char = text[index]
        if quote == "'":
            out.append(char)
            if char == "'":
                quote = ""
            index += 1
            continue
        if char == "\\" and index + 1 < length:
            if text[index + 1] != "\n":
                out.append(text[index : index + 2])
            index += 2
            continue
        if char in "'\"" and (not quote or quote == char):
            quote = "" if quote else char
        out.append(char)
        index += 1
    return "".join(out)


#: What a glob character the shell does not expand (quoted or escaped) is
#: read as: a letter of the word, so `find -name '.*'` is no path that can
#: be `..`, while an unquoted `.*` is.
_LITERAL_GLOB = {"*": "\ue000", "?": "\ue001", "[": "\ue002", "{": "\ue003"}


def _unmask(text: str) -> str:
    """*text* with literal glob characters shown as themselves again."""
    for char, literal in _LITERAL_GLOB.items():
        text = text.replace(literal, char)
    return text


def _mask_quoted_globs(text: str) -> str:
    """*text* with the glob characters inside quotes, or after a backslash, made literal."""
    out: list[str] = []
    quote = ""
    index, length = 0, len(text)
    while index < length:
        char = text[index]
        if quote:
            if quote != "'" and char == "\\" and index + 1 < length:
                out.append(char + _LITERAL_GLOB.get(text[index + 1], text[index + 1]))
                index += 2
                continue
            if char == quote:
                quote = ""
            out.append(_LITERAL_GLOB.get(char, char) if quote else char)
            index += 1
            continue
        if char == "\\" and index + 1 < length:
            out.append(char + _LITERAL_GLOB.get(text[index + 1], text[index + 1]))
            index += 2
            continue
        if char in "'\"":
            quote = char
        out.append(char)
        index += 1
    return "".join(out)


def _lex_loosely(text: str) -> list[str]:
    """*text*, which has no quotes left, as words; a trailing backslash is dropped."""
    try:
        return _lex(_without_trailing_backslash(text))
    except ValueError:
        return _lex(text.replace("\\", " "))


def _without_trailing_backslash(text: str) -> str:
    """*text* without a backslash it ends in (the shell reads it as nothing to escape)."""
    stripped = text.rstrip()
    return stripped[:-1] if stripped.endswith("\\") else text


def _lex(text: str) -> list[str]:
    lexer = shlex.shlex(text, posix=True, punctuation_chars="();<>|&\n")
    lexer.whitespace = " \t\r"
    lexer.whitespace_split = True
    lexer.commenters = ""
    return list(lexer)


#: A path-like run of characters inside a larger word or text: what is left
#: between quotes, brackets, separators and operators. `open('/etc/x')`
#: holds `/etc/x`; `print(10 / 2)` holds only `/`.
_INNER_TOKEN = re.compile(r"[^\s'\"`(),;:=<>|&{}\[\]!\\$]+")


def _refuse_inner_text(
    text: str, root: Path | None, base: Path | None, *, word: bool = True
) -> str | None:
    """Why a path inside *text* (a quoted argument, a program's input) is outside.

    Each path-like piece in it is judged as a word is, with two exceptions
    that are not paths in code: a piece of slashes only (`10 / 2`, `//`) and
    a `~` that is not a quoted `'~'` or the start of `~/`. When *text* is a
    shell word, a piece that is the whole word was already checked as one.
    """
    for match in _INNER_TOKEN.finditer(text):
        piece = match.group()
        if word and piece == text:
            continue  # the word itself, already checked
        if piece.startswith("~"):
            quoted = (
                match.start() > 0
                and match.end() < len(text)
                and text[match.start() - 1] in "'\""
                and text[match.end()] in "'\""
            )
            if piece.startswith("~/") or (piece == "~" and quoted):
                return _HOME_REFUSAL
            continue
        if not piece.strip("/"):
            continue
        for candidate in _candidates(piece):
            refusal = _refuse_word(candidate, root, base)
            if refusal:
                return refusal
    return None


def _candidates(word: str) -> list[str]:
    """The word itself, plus an option's or assignment's value.

    A value can follow `=` (``--file=/etc/passwd``) or be glued to a short
    option (``-f/etc/passwd``, ``-cf/etc/passwd``, ``-o../x``): `file`,
    `grep`, `sort`, `cp` and most programs read ``-fVALUE`` as ``-f VALUE``.
    """
    if word in _OPERATORS:
        return []
    found = [word]
    match = _ASSIGNMENT.match(word)
    if match and match.group("value"):
        found.append(match.group("value"))
    glued = _glued_value(word)
    if glued:
        found.append(glued)
    return found


def _glued_value(word: str) -> str | None:
    """The path a short option's glued value starts, or None.

    After the dash, option letters and digits (``-cf``) run up to the first
    other character; from there on is the value when it starts a path the
    check reads (``/``, ``~`` or ``.``). A value that starts with a letter is
    relative, and a ``..`` in it is already seen in the whole word, whose
    first part is one name either way.
    """
    if not word.startswith("-") or word.startswith("--"):
        return None
    index = 1
    while index < len(word) and word[index].isascii() and word[index].isalnum():
        index += 1
    if index < 2 or index >= len(word) or word[index] not in "/~.":
        return None
    return word[index:]


#: Device files a command may name: they read or write nothing of the
#: machine's. `find . -name x 2>/dev/null` was refused as reaching outside the
#: workspace (DR-085).
_HARMLESS_DEVICES = frozenset(
    f"/dev/{name}" for name in ("null", "stdin", "stdout", "stderr", "zero", "random", "urandom")
)


#: Characters a shell expands in a path: ``rm -rf /*`` names every top-level
#: directory even though no directory is called ``*``.
_GLOB = re.compile(r"[*?\[{]")
#: The innermost brace list in a word: `{a,b}`.
_BRACES = re.compile(r"\{([^{}]*,[^{}]*)\}")
#: The most words one word's brace lists are expanded to before it is refused.
_MAX_ALTERNATIVES = 64


def _brace_alternatives(word: str) -> list[str] | None:
    """The words *word*'s brace lists expand to (bash does; dash does not), or None if too many."""
    pending, done = [word], []
    while pending:
        current = pending.pop()
        match = _BRACES.search(current)
        if match is None:
            done.append(current)
        else:
            pending.extend(
                current[: match.start()] + choice + current[match.end() :]
                for choice in match.group(1).split(",")
            )
        if len(pending) + len(done) > setting(
            "shell.max_brace_alternatives", _MAX_ALTERNATIVES
        ):
            return None
    return done


def _as_parents(word: str) -> str:
    """*word* with each part a glob could expand to `..` written as `..`.

    `.?`, `.*` and `.[.]` match `..` (a leading dot is matched only by a dot,
    so `*` and `?.` do not). Only an unquoted glob is one: a quoted one
    (`find . -name '.*'`) reaches here with its glob characters made literal
    (`_mask_quoted_globs`).
    """
    if not _GLOB.search(word):
        return word
    return "/".join(".." if _may_be_parent(part) else part for part in word.split("/"))


def _may_be_parent(part: str) -> bool:
    return bool(_GLOB.search(part)) and not part.startswith(("*", "?")) and fnmatch.fnmatchcase("..", part)


def _refuse_word(word: str, root: Path | None, base: Path | None) -> str | None:
    if word.startswith("~"):
        return _HOME_REFUSAL
    if word in _HARMLESS_DEVICES:
        return None
    if "{" in word:
        alternatives = _brace_alternatives(word)
        if alternatives is None:
            return f"Error: command has too many brace alternatives to check ({_unmask(word)[:80]})."
        for alternative in alternatives:
            if alternative != word:
                refusal = _refuse_word(alternative, root, base)
                if refusal:
                    return refusal
    view = _as_parents(word)
    if word.startswith("/"):
        first = word.lstrip("/").split("/", 1)[0]
        names_machine = (
            not first or bool(_GLOB.search(first)) or Path("/", first).exists()
        )
        if names_machine and not _lands_inside(Path(view), root):
            return (
                f"Error: command references an absolute path outside the "
                f"workspace ({_unmask(word)}). Use paths relative to the workspace root."
            )
        return None
    if ".." in view.split("/") and not _lands_inside(_resolve(view, base), root):
        return (
            f"Error: command references a parent path outside the workspace "
            f"({_unmask(word)}). Use paths relative to the workspace root."
        )
    return None


def _resolve(word: str, base: Path | None) -> Path:
    path = Path(word)
    if not path.is_absolute() and base is not None:
        path = base / path
    return path


def _lands_inside(path: Path, root: Path | None) -> bool:
    """Whether *path*, normalised, is the workspace root or beneath it."""
    if root is None:
        return False
    try:
        normal = Path(os.path.normpath(path))
        root_normal = Path(os.path.normpath(root.resolve()))
        resolved = normal.resolve() if normal.exists() else normal
    except (OSError, RuntimeError):
        return False
    return resolved == root_normal or root_normal in resolved.parents
