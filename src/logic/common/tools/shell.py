"""Shell execution handler.

``run_command`` is approval-gated in the shared executor (DR-012); the checks
here are the second, independent layer: they keep an *approved* command from
reaching outside the workspace by way of an absolute path, a parent-directory
traversal, or a ``cd``. Approval answers "should this run at all"; these
checks answer "can it reach past the workspace even so".

The checks read the command as shell words and judge a path by where it
lands, not by how the text looks (DR-084): a word that starts with ``/``,
``~``, ``..`` or follows ``cd`` is resolved, and refused only when it reaches
outside the workspace. Text inside a quoted argument — ``print(10 / 2)``, a
``sed`` address, a grep pattern for ``"/api"`` — is one word that does not
start with a path, so it is not a path.

**These checks are not a sandbox, and must not be described as one.** They
read the command string, so they catch the mistake a model
actually makes — reaching for ``/etc/...`` or ``~/`` out of habit — and they
do not survive deliberate evasion: a subshell, an expanded variable, or a
base64-decoded path all reach the shell unexamined. That is acceptable only
because approval is the real gate and a human has read the command. Anything
stronger needs OS-level confinement, which is a separate decision from this
one.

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
#: Characters a shell expands in a path: ``rm -rf /*`` names every top-level
#: directory even though no directory is called ``*``.
_GLOB = re.compile(r"[*?\[{]")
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
            limit = min(asked + 5, COMMAND_MAX_TIMEOUT_SECONDS)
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
        )
        # Said here too, or a model that keeps sending the wrong cwd with
        # background=true is never told (DR-085, #74).
        if isinstance(started, NothingStarted):
            return started
        # Its first output is output too: noted as the foreground's is (#71).
        result = moved + started
        return result + invisible_note(result)

    try:
        completed = subprocess.run(  # noqa: S602 - shell is the point of this tool
            command,
            shell=True,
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
_COMMAND_BREAKS = frozenset({";", "&", "&&", "|", "||", "(", ")"})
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
    if _HOME_VAR.search(_strip_heredocs(command)):
        return _HOME_REFUSAL
    base = cwd or root
    words = _words(command)
    for index, word in enumerate(words):
        if index and words[index - 1] == "cd":
            # `cd` alone goes home; anything else must land in the workspace.
            continue
        for candidate in _candidates(word):
            refusal = _refuse_word(candidate, root, base)
            if refusal:
                return refusal
    for index, word in enumerate(words):
        if word != "cd":
            continue
        target = words[index + 1] if index + 1 < len(words) else ""
        if target in _OPERATORS:
            target = ""
        if not target or target in {"-", "~"} or not _lands_inside(
            _resolve(_as_parents(target), base), root
        ):
            return (
                "Error: command changes to a directory outside the workspace; "
                "use the 'cwd' argument or a path inside the workspace instead."
            )
    return None


_HOME_REFUSAL = (
    "Error: command references the home directory. "
    "Use paths relative to the workspace root."
)

#: Shell operators split into words of their own, so `cat</etc/passwd` and
#: `ls;cd ..` are read as the separate commands a shell would run.
_OPERATORS = frozenset({";", "&", "&&", "|", "||", "(", ")", "<", ">", ">>", "<<"})


#: The start of a here-document: `<<EOF`, `<<-'EOF'`, `<< "END"`.
_HEREDOC = re.compile(r"<<-?[ \t]*(['\"]?)(?P<tag>\w+)\1")


def _strip_heredocs(command: str) -> str:
    """*command* with every here-document's body removed.

    A body is the input of the program it is fed to — Python the model
    wrote to check something (DR-084) — not shell words: `print(10 / 2)` in
    one is arithmetic, not a path.
    """
    lines = command.split("\n")
    kept: list[str] = []
    index = 0
    while index < len(lines):
        line = lines[index]
        kept.append(line)
        index += 1
        tags = [match.group("tag") for match in _HEREDOC.finditer(line)]
        for tag in tags:
            while index < len(lines) and lines[index].strip() != tag:
                index += 1
            index += 1  # the closing tag
    return "\n".join(kept)


def _words(command: str) -> list[str]:
    """*command* as shell words, quotes removed; whitespace-split if unbalanced."""
    command = _strip_heredocs(command)
    try:
        lexer = shlex.shlex(command, posix=True, punctuation_chars=True)
        lexer.whitespace_split = True
        lexer.commenters = ""
        return list(lexer)
    except ValueError:
        return command.split()


def _candidates(word: str) -> list[str]:
    """The word itself, plus an option's or assignment's value."""
    if word in _OPERATORS:
        return []
    found = [word]
    match = _ASSIGNMENT.match(word)
    if match and match.group("value"):
        found.append(match.group("value"))
    return found


#: Device files a command may name: they read or write nothing of the
#: machine's. `find . -name x 2>/dev/null` was refused as reaching outside the
#: workspace (DR-085).
_HARMLESS_DEVICES = frozenset(
    f"/dev/{name}" for name in ("null", "stdin", "stdout", "stderr", "zero", "random", "urandom")
)


def _refuse_word(word: str, root: Path | None, base: Path | None) -> str | None:
    if word.startswith("~"):
        return _HOME_REFUSAL
    if word in _HARMLESS_DEVICES:
        return None
    if word.startswith("/"):
        first = word.lstrip("/").split("/", 1)[0]
        names_machine = (
            not first or bool(_GLOB.search(first)) or Path("/", first).exists()
        )
        if names_machine and not _lands_inside(Path(word), root):
            return (
                f"Error: command references an absolute path outside the "
                f"workspace ({word}). Use paths relative to the workspace root."
            )
        return None
    parts = word.split("/")
    if any(_could_be_parent(part) for part in parts) and not _lands_inside(
        _resolve(_as_parents(word), base), root
    ):
        return (
            f"Error: command references a parent path outside the workspace "
            f"({word}). Use paths relative to the workspace root."
        )
    return None


def _could_be_parent(segment: str) -> bool:
    """Whether the shell could turn one path *segment* into `..`.

    `..` itself, or a pattern the shell expands to it (GHSA-h364-hrpq-qcrq):
    `.[.]`, `.?`, `.*` and `.[!a]` match `..` in `sh`, and bash's brace
    expansion makes `..` of `.{.,}`. A pattern matches a leading `.` only with
    a literal `.`, so `*`, `?.` and `[.].` never do.
    """
    if segment == "..":
        return True
    if not _GLOB.search(segment):
        return False
    alternatives = _brace_alternatives(segment)
    if alternatives is None:
        return True  # too many to look at: assume the worst
    return any(
        alternative == ".."
        or (alternative.startswith(".") and fnmatch.fnmatchcase(".", alternative[1:]))
        for alternative in alternatives
    )


def _as_parents(word: str) -> str:
    """*word* with every segment that could be `..` written as `..`."""
    return "/".join(".." if _could_be_parent(part) else part for part in word.split("/"))


#: How many brace alternatives `_brace_alternatives` looks at before giving up.
_BRACE_LIMIT = 256


def _brace_alternatives(text: str) -> list[str] | None:
    """Every word bash's brace expansion makes of *text* (`a{b,c}` gives `ab`,
    `ac`), or ``None`` when there would be more than `_BRACE_LIMIT`."""
    found = [text]
    for _ in range(_BRACE_LIMIT):
        expanded: list[str] = []
        changed = False
        for item in found:
            group = _first_brace_group(item)
            if group is None:
                expanded.append(item)
                continue
            start, end, choices = group
            changed = True
            expanded.extend(item[:start] + choice + item[end + 1 :] for choice in choices)
        if len(expanded) > _BRACE_LIMIT:
            return None
        found = expanded
        if not changed:
            return found
    return None


def _first_brace_group(text: str) -> tuple[int, int, list[str]] | None:
    """The first `{…,…}` in *text*: where it opens and closes, and its choices
    split at top-level commas."""
    for start, char in enumerate(text):
        if char != "{":
            continue
        depth, current = 0, ""
        choices: list[str] = []
        for index in range(start + 1, len(text)):
            inner = text[index]
            if inner == "{":
                depth += 1
            elif inner == "}" and depth:
                depth -= 1
            elif inner == "}":
                if choices:
                    return start, index, [*choices, current]
                break
            elif inner == "," and not depth:
                choices.append(current)
                current = ""
                continue
            current += inner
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
