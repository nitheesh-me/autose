"""What "allow this for the rest of the session" covers (DR-048).

An approval answers one call (DR-012). Saying yes to the same kind of call
again and again teaches people to stop reading, so every adapter offers a
standing yes for the session. This module decides how wide that yes is, once,
for every adapter:

* ``run_command`` — the command's leading words: ``pytest``, ``python -m
  pytest``, ``git status``, ``npm run test``. A later command is covered only
  when its own leading words come out the same, so allowing ``git status``
  does not allow ``git push``. Allowing the whole tool would allow any command
  at all.
* ``fetch_url`` — the host: "pages on docs.python.org".
* anything else (``web_search``, and the edit tools when a workspace gates
  them) — the tool, as before.

Shaping a command's output does not change what it does, so it is set aside
before the command is judged (DR-050): ``2>&1``, sending output to
``/dev/null``, and a trailing pipe into a read-only filter (``| tail -5``,
``| head``, ``| grep x``, ``| wc -l``, ``| cat``). ``pip install -r
requirements.txt 2>&1 | tail -5`` is judged as ``pip install -r
requirements.txt``.

A chain of commands joined by ``&&``, ``||`` or ``;`` is judged part by part
(DR-052): ``cd`` is neutral, and every other part must be allowable on its
own. The standing yes for ``cd app && python gen_docs.py`` is the yes for
``python gen_docs.py``; for ``pip install x && pytest`` it is two, one per
part, and a later chain runs unasked only when every one of its parts is
allowed.

A command meant to keep running — a trailing ``&``, with or without a
leading ``nohup`` — is judged without those (DR-062): the process manager
runs exactly the rest, so ``npm run dev &`` is covered by ``npm run dev``.

Some commands are never covered by a standing yes and must be answered one
call at a time: anything else using shell syntax (``;``, ``&&``, pipes, redirects,
``$(…)``), wrappers that run an arbitrary command (``sudo``, ``env``,
``xargs``, ``sh -c``, ``python -c``), and commands that destroy or publish
(``rm``, ``chmod``, ``git push``). These are word checks, not a sandbox: they
narrow what one click allows, and the call is still recorded as an event.
"""

from __future__ import annotations

import re
import shlex
from collections.abc import Iterable
from dataclasses import dataclass
from urllib.parse import urlparse

from .approval import ApprovalRequest
from .processes import background_form

__all__ = ["Allowance", "AllowanceOffer", "allowance_for_rule", "offer_for", "standing_for"]


@dataclass(frozen=True)
class Allowance:
    """A standing yes for one session: a tool, narrowed by *pattern*."""

    tool: str
    #: The command's leading words, or the host; empty for the whole tool.
    pattern: str = ""

    @property
    def key(self) -> str:
        return f"{self.tool}:{self.pattern}"

    @property
    def label(self) -> str:
        """What it covers, as a phrase: "pytest … commands"."""
        if self.tool == "run_command":
            return f"{self.pattern} … commands"
        if self.tool == "fetch_url":
            return f"pages on {self.pattern}"
        return _TOOL_PHRASES.get(self.tool, f"{self.tool.replace('_', ' ')} calls")

    def covers(self, request: ApprovalRequest) -> bool:
        """Whether this allowance alone covers *request*."""
        return standing_for(request, (self,)) is self

    def to_dict(self) -> dict[str, str]:
        return {"id": self.key, "tool": self.tool, "pattern": self.pattern, "label": self.label}


@dataclass(frozen=True)
class AllowanceOffer:
    """What a standing yes for this call would cover, or why there is none."""

    allowance: Allowance | None
    #: Why only "once" is offered, when ``allowance`` is None.
    reason: str = ""
    #: The other parts of a chain, each needing its own yes (DR-052).
    also: tuple[Allowance, ...] = ()

    @property
    def every(self) -> tuple[Allowance, ...]:
        """Every allowance this call needs; empty when it can only be once."""
        return () if self.allowance is None else (self.allowance, *self.also)

    @property
    def label(self) -> str:
        return " and ".join(item.label for item in self.every)

    def to_dict(self) -> dict[str, object] | None:
        if self.allowance is None:
            return None
        payload: dict[str, object] = dict(self.allowance.to_dict())
        payload["label"] = self.label
        payload["patterns"] = [item.pattern for item in self.every]
        return payload


_TOOL_PHRASES = {
    "web_search": "web searches",
    "write_file": "file writes",
    "edit_file": "file edits",
}

#: Shell syntax that chains, pipes, redirects, substitutes or backgrounds. A
#: command using any of it is several things at once, and the leading words
#: no longer describe what it does.
_SHELL_SYNTAX = re.compile(r"[;&|<>`\n\r]|\$[({]")

#: Output shaping that does not change what a command does (DR-050): stderr
#: merged into stdout, or output thrown away.
_DISCARD = re.compile(r"\s+(?:2>&1|[12]?>\s*/dev/null|&>\s*/dev/null)(?=\s|$)")

#: A trailing pipe into a filter that only reads: its arguments may not hold
#: any further shell syntax, so `| grep x > out` or `| tail $(…)` stay out.
#: (`sort -o` and `uniq in out` write files, so neither is here.)
_READ_ONLY_FILTER = re.compile(
    r"\s*\|\s*(?:tail|head|grep|egrep|fgrep|wc|cat)(?:\s+[^;&|<>`$()\n\r]*)?\s*$"
)

#: Commands that run whatever command they are given.
_WRAPPERS = frozenset(
    {
        "sudo", "doas", "su", "env", "xargs", "nohup", "timeout", "watch", "nice",
        "ionice", "time", "exec", "eval", "command", "builtin", "source", ".",
        "sh", "bash", "zsh", "dash", "fish", "ksh", "ssh", "parallel", "script",
        "busybox", "chroot", "unshare", "flock", "stdbuf", "setsid", "strace",
    }
)

#: Shell reserved words. Each runs, tests or loops over the words after it,
#: so the program named first is not what runs: allowing `! true` must not
#: allow `! rm -rf .` (GHSA-6r79-m84v-487c).
_SHELL_KEYWORDS = frozenset(
    {
        "!", "coproc", "{", "}", "(", ")", "[[", "]]", "if", "then", "elif", "else",
        "fi", "while", "until", "for", "in", "do", "done", "case", "esac", "select",
        "function",
    }
)

#: Programs whose first argument is a program in their own language: a
#: `sed` script can run commands (`e`) and write files (`w`, `-i`), an `awk`
#: one can call `system()`. Like `python -c`, they are inline code.
_INLINE_PROGRAMS = frozenset({"sed", "gsed", "awk", "gawk", "mawk", "nawk"})

#: Commands whose next word is the program they run: the script or module is
#: part of what was allowed, and an inline program (`-c`, `-e`) never is.
_INTERPRETERS = re.compile(
    r"^(python[0-9.]*|pypy[0-9.]*|node|nodejs|deno|bun|ruby|perl|php|lua|Rscript|"
    r"npx|bunx|uvx|pipx|java|dotnet)$"
)

#: Flags with which an interpreter only reports on itself and exits.
_INFO_FLAGS = frozenset({"--version", "-V", "-VV", "--help", "-h"})

#: Commands with subcommands: the subcommand is part of what was allowed.
_SUBCOMMANDS = frozenset(
    {
        "git", "npm", "pnpm", "yarn", "uv", "cargo", "go", "pip", "pip3", "poetry",
        "pipenv", "hatch", "pdm", "conda", "mamba", "make", "just", "gh", "docker",
        "podman", "kubectl", "helm", "terraform", "mvn", "gradle", "rustup", "brew",
        "apt", "apt-get", "dnf", "pacman", "systemctl", "journalctl", "nix", "mix",
        "bundle", "rake", "composer", "swift", "zig", "tox", "nox", "ruff", "mypy",
    }
)

#: Subcommands that group actions of their own: the action is part of what was
#: allowed, so allowing `git submodule status` does not allow `git submodule
#: foreach …`, nor `gh repo view` `gh repo delete` (GHSA-6r79-m84v-487c). Every
#: `gh` subcommand is such a group.
_GROUPS = frozenset(
    {
        *(("git", sub) for sub in (
            "submodule", "remote", "worktree", "notes", "bisect", "lfs", "sparse-checkout",
            "reflog", "maintenance", "bundle", "replace", "hook", "range-diff",
        )),
        *((tool, sub) for tool in ("docker", "podman") for sub in (
            "compose", "volume", "system", "image", "container", "network", "builder",
            "buildx", "context", "plugin", "secret", "config", "swarm", "node", "service",
            "stack", "manifest", "trust", "machine", "pod",
        )),
        ("uv", "pip"), ("uv", "python"), ("uv", "cache"), ("uv", "self"),
        *(("npm", sub) for sub in (
            "cache", "config", "owner", "dist-tag", "team", "access", "token", "org",
            "profile", "hook",
        )),
        ("pnpm", "store"), ("yarn", "cache"), ("yarn", "config"),
        ("pip", "cache"), ("pip", "config"), ("pip3", "cache"), ("pip3", "config"),
        ("poetry", "env"), ("poetry", "cache"), ("poetry", "self"), ("poetry", "source"),
        ("poetry", "config"), ("conda", "env"), ("conda", "config"), ("mamba", "env"),
        ("kubectl", "config"), ("kubectl", "rollout"), ("helm", "repo"), ("helm", "plugin"),
        ("helm", "registry"), ("terraform", "state"), ("terraform", "workspace"),
        ("rustup", "toolchain"), ("rustup", "component"), ("rustup", "target"),
        ("rustup", "self"), ("rustup", "override"), ("brew", "services"),
        ("nix", "profile"), ("nix", "store"),
    }
)

#: A group's actions that delete, stop, overwrite, publish, change settings
#: or run an arbitrary command: one call at a time, always.
_DESTRUCTIVE_ACTIONS = frozenset(
    {
        "delete", "remove", "rm", "rmi", "prune", "purge", "clean", "clear", "drop",
        "uninstall", "destroy", "kill", "stop", "down", "archive", "unarchive", "rename",
        "transfer", "sync", "set", "set-url", "set-head", "set-branches", "unset", "reset",
        "edit", "push", "publish", "deploy", "lock", "revoke", "logout", "foreach", "run",
        "exec", "up", "start", "restart", "create", "expire", "close", "merge", "comment",
        "cancel", "rerun", "disable", "enable", "fork", "clone", "import", "move", "mv",
        "use", "use-context", "set-context",
        "set-credentials", "undo", "rollback", "pull", "migrate", "copy", "cp", "replace",
    }
)

#: `gh` changes things on GitHub with almost every action; these only read.
_GH_READ_ACTIONS = frozenset({"view", "list", "ls", "status", "diff", "checks", "search"})

#: Subcommands that run the command after them; that command is part of the
#: pattern in turn (`uv run pytest`, `npm run test`).
_RUNNERS = frozenset(
    {
        ("uv", "run"), ("uv", "tool"), ("npm", "run"), ("npm", "exec"), ("pnpm", "run"),
        ("pnpm", "exec"), ("pnpm", "dlx"), ("yarn", "run"), ("yarn", "exec"), ("yarn", "dlx"),
        ("poetry", "run"), ("pipenv", "run"), ("hatch", "run"), ("pdm", "run"),
        ("conda", "run"), ("mamba", "run"), ("nix", "run"), ("nix", "shell"),
        ("bundle", "exec"),
    }
)

#: Subcommands that build and run the project itself, whatever their flags.
_PROJECT_RUNNERS = frozenset({("go", "run"), ("cargo", "run"), ("cargo", "test"), ("go", "test")})

#: Subcommands that run an arbitrary container or remote command.
_ARBITRARY = frozenset(
    {
        ("docker", "run"), ("docker", "exec"), ("podman", "run"), ("podman", "exec"),
        ("kubectl", "exec"), ("kubectl", "run"), ("gh", "api"), ("git", "config"),
        ("git", "difftool"), ("git", "mergetool"), ("gh", "extension"), ("gh", "alias"),
    }
)

#: Commands that delete, overwrite permissions, stop processes or publish.
#: One call at a time, always.
_DESTRUCTIVE = frozenset(
    {
        "rm", "rmdir", "dd", "shred", "mkfs", "chmod", "chown", "chgrp", "kill",
        "pkill", "killall", "shutdown", "reboot", "truncate", "curl", "wget",
        # Commands that overwrite files: a shell command's writes are not
        # journalled, so `/undo` cannot put the old contents back. `tar` and
        # `zip` also run a program an option names (`--to-command`, `-TT`).
        "mv", "cp", "tee", "ln", "install", "rsync", "unlink", "sponge", "patch",
        "tar", "zip", "unzip",
    }
)

#: Options that make an otherwise read-only command write a file or run a
#: program: `git diff --output=src/main.py`, `git grep -O<program>`,
#: `sort -o file`. Matched as the whole word or its `=`/attached form.
_WRITING_OPTIONS = {
    "git": ("--output", "-O", "--open-files-in-pager", "--ext-diff"),
    "sort": ("-o", "--output"),
}
_DESTRUCTIVE_SUBCOMMANDS = frozenset(
    {
        ("git", "push"), ("git", "reset"), ("git", "clean"), ("git", "rebase"),
        ("git", "checkout"), ("git", "restore"), ("git", "rm"), ("git", "branch"),
        ("git", "tag"), ("git", "stash"), ("git", "filter-branch"), ("npm", "publish"),
        ("pnpm", "publish"), ("yarn", "publish"), ("cargo", "publish"), ("uv", "publish"),
        ("poetry", "publish"), ("gh", "release"), ("gh", "pr"), ("docker", "push"),
        ("docker", "rm"), ("docker", "rmi"), ("kubectl", "delete"), ("terraform", "apply"),
        ("terraform", "destroy"), ("pip", "uninstall"), ("pip3", "uninstall"),
        ("systemctl", "stop"), ("systemctl", "disable"),
    }
)

#: `find` actions that run or delete.
_FIND_ACTIONS = frozenset(
    {"-exec", "-execdir", "-ok", "-okdir", "-delete", "-fprint", "-fprint0", "-fprintf", "-fls"}
)


def offer_for(request: ApprovalRequest) -> AllowanceOffer:
    """The standing yes this call could be given, or why it can only be once."""
    tool = request.tool_name
    if tool == "run_command":
        command = request.arguments.get("command")
        if not isinstance(command, str) or not command.strip():
            return AllowanceOffer(None, "there is no command to describe")
        # DR-062: a trailing `&` (and a leading `nohup`) asks for the command
        # to keep running, and the process manager runs it without them; so
        # it is judged without them too — no wider, since what runs is the
        # same words.
        parts, reason = _chain_patterns(background_form(command) or command)
        if parts is None:
            return AllowanceOffer(None, reason)
        allowances = tuple(Allowance(tool, " ".join(words)) for words in parts)
        return AllowanceOffer(allowances[0], also=allowances[1:])
    if tool == "fetch_url":
        url = request.arguments.get("url")
        host = urlparse(url).hostname if isinstance(url, str) else None
        if not host:
            return AllowanceOffer(None, "the address has no host")
        return AllowanceOffer(Allowance(tool, host.lower()))
    return AllowanceOffer(Allowance(tool))


def _without_output_shaping(command: str) -> str:
    """The command with its output shaping set aside (DR-050)."""
    text = command.strip()
    while True:
        trimmed = _READ_ONLY_FILTER.sub("", text, count=1)
        if trimmed == text:
            break
        text = trimmed.rstrip()
    return _DISCARD.sub("", f" {text}").strip()


#: What each piece of shell syntax does, in the order a reason names them.
_SYNTAX_WORDS = (
    (re.compile(r">"), "writes to a file (>)"),
    (re.compile(r"&&|\|\||;|\n|\r"), "chains commands (&&, ;)"),
    (re.compile(r"(?<![|])\|(?![|])"), "pipes into another program (|)"),
    (re.compile(r"\$\(|`|\$\{"), "runs a command inside it ($(…))"),
    (re.compile(r"<"), "reads input from a file (<)"),
    (re.compile(r"(?<![&>])&(?![&>])"), "runs something in the background (&)"),
)


def _syntax_reason(command: str) -> str:
    """Name what the shell syntax in *command* does, rather than list it all."""
    found = [words for pattern, words in _SYNTAX_WORDS if pattern.search(command)]
    if not found:
        return "it uses shell syntax"
    named = found[0] if len(found) == 1 else f"{', '.join(found[:-1])} and {found[-1]}"
    return f"it {named}"


def standing_for(request: ApprovalRequest, allowances: Iterable[Allowance]) -> Allowance | None:
    """The allowance that answers *request* when *allowances* cover every part
    of it, else ``None``. Re-derived from the new call rather than compared by
    prefix, so every rule that refused to offer a standing yes also refuses to
    match one: `pytest; rm -rf .` has no pattern, so nothing covers it."""
    needed = offer_for(request).every
    if not needed:
        return None
    have = {item.key: item for item in allowances}
    if all(item.key in have for item in needed):
        return have[needed[0].key]
    return None


def _split_chain(command: str) -> list[str]:
    """*command* cut at ``&&``, ``||``, ``;`` and newlines outside quotes."""
    parts: list[str] = []
    current: list[str] = []
    quote = ""
    i = 0
    while i < len(command):
        char = command[i]
        if quote:
            current.append(char)
            if char == "\\" and quote == '"' and i + 1 < len(command):
                current.append(command[i + 1])
                i += 1
            elif char == quote:
                quote = ""
        elif char in "'\"":
            quote = char
            current.append(char)
        elif command.startswith(("&&", "||"), i):
            parts.append("".join(current))
            current = []
            i += 1
        elif char in ";\n\r":
            parts.append("".join(current))
            current = []
        else:
            current.append(char)
        i += 1
    parts.append("".join(current))
    return [part.strip() for part in parts if part.strip()]


def _chain_patterns(command: str) -> tuple[list[list[str]] | None, str]:
    """The leading words of each part of a chain, or why it can only be once."""
    parts = _split_chain(command)
    chained = len(parts) > 1
    patterns: list[list[str]] = []
    for part in parts:
        try:
            words = shlex.split(_without_output_shaping(part))
        except ValueError:
            words = []
        if words and words[0] == "cd" and len(words) <= 2 and not _SHELL_SYNTAX.search(part):
            continue  # changing directory decides nothing on its own
        found, reason = _command_pattern(part)
        if found is None:
            if chained:
                name = words[0] if words else part.split()[0] if part.split() else "a part"
                # "one part (echo) writes to a file (>)", or the part's own
                # reason when it already names the command ("rm can only…").
                return None, f"one part ({name}) {reason[3:]}" if reason.startswith("it ") else reason
            return None, reason
        if found not in patterns:
            patterns.append(found)
    return (patterns or [["cd"]]), ""


def _command_pattern(command: str) -> tuple[list[str] | None, str]:
    command = _without_output_shaping(command)
    if _SHELL_SYNTAX.search(command):
        return None, _syntax_reason(command)
    try:
        words = shlex.split(command)
    except ValueError:
        return None, "it could not be split into words"
    if not words:
        return None, "it is empty"
    if "=" in words[0] and not words[0].startswith("="):
        return None, "it sets environment variables first"
    if words[0] == "find" and _FIND_ACTIONS & set(words):
        return None, "find with -exec, -delete or -fprint runs, deletes or writes things"
    return _pattern_from(words)


def _writing_option(name: str, rest: list[str]) -> str | None:
    """The option in *rest* that makes *name* write a file or run a program.

    A long option counts alone or with `=value`; a short one anywhere in a
    cluster (`sort -no out` is `-n -o out`), since what follows it is its value.
    """
    for word in rest:
        if word == "--":
            break
        for option in _WRITING_OPTIONS.get(name, ()):
            if option.startswith("--"):
                if word == option or word.startswith(f"{option}="):
                    return option
            elif word.startswith("-") and not word.startswith("--") and option[1] in word[1:]:
                return option
    return None


def _pattern_from(words: list[str]) -> tuple[list[str] | None, str]:
    program = words[0]
    name = program.rsplit("/", 1)[-1]
    rest = words[1:]
    if program in _SHELL_KEYWORDS or program.startswith(("(", "{")):
        # `! rm -rf .`, `coproc rm …`, `(rm …)`, `{rm,-rf,.}`: what runs is
        # inside, not the first word.
        return None, f"{program} runs the command after it as part of the shell's own syntax"
    if name in _WRAPPERS:
        return None, f"{name} runs whatever command it is given"
    if name in _DESTRUCTIVE:
        return None, f"{name} can only be allowed one call at a time"
    if name in _INLINE_PROGRAMS:
        return None, f"{name} runs the script it is given, which can write files or run commands"
    option = _writing_option(name, rest)
    if option is not None:
        return None, f"{option} makes {name} write a file or run a program"
    if _INTERPRETERS.match(name):
        if not rest:
            return None, f"{name} with no script runs whatever it reads"
        if rest[0] == "-m" and len(rest) > 1 and not rest[1].startswith("-"):
            if rest[1] in _SUBCOMMANDS:
                # `python -m pip install` is `pip install`, narrowed the same way.
                inner, reason = _pattern_from(rest[1:])
                return (None, reason) if inner is None else ([program, "-m", *inner], "")
            return [program, "-m", rest[1]], ""
        if rest[0] in _INFO_FLAGS:
            # `python3 --version` prints and exits; nothing it is given runs.
            return [program, rest[0]], ""
        if rest[0].startswith("-"):
            return None, f"{name} {rest[0]} runs code given inline or chosen by a flag"
        return [program, rest[0]], ""
    if name in _SUBCOMMANDS:
        if not rest:
            return [program], ""
        sub = rest[0]
        if sub.startswith("-"):
            # `git -C elsewhere …`, `npm --prefix …`: options before the
            # subcommand change what it acts on.
            return None, f"options before the {name} subcommand change what it acts on"
        if (name, sub) in _ARBITRARY:
            return None, f"{name} {sub} runs an arbitrary command"
        if (name, sub) in _DESTRUCTIVE_SUBCOMMANDS:
            return None, f"{name} {sub} can only be allowed one call at a time"
        if (name, sub) in _PROJECT_RUNNERS:
            return [program, sub], ""
        if (name, sub) in _RUNNERS:
            if len(rest) < 2:
                return [program, sub], ""
            if rest[1].startswith("-"):
                return None, f"options to {name} {sub} change what it runs"
            inner, reason = _pattern_from(rest[1:])
            if inner is None:
                return None, reason
            return [program, sub, *inner], ""
        if name == "gh" or (name, sub) in _GROUPS:
            return _group_pattern(program, name, sub, rest[1:])
        return [program, sub], ""
    return [program], ""


def _group_pattern(
    program: str, name: str, sub: str, rest: list[str]
) -> tuple[list[str] | None, str]:
    """The pattern for `name sub …` when *sub* is a group of actions: the
    action is part of it, and a destructive action is never offered."""
    action = next((index for index, word in enumerate(rest) if not word.startswith("-")), None)
    if action is None:
        # Options only (`git remote -v`, `gh status`): exactly these words.
        return [program, sub, *rest], ""
    if action > 0:
        # `gh repo -R owner/x delete`: an option before the action may take the
        # next word as its value, so the action cannot be told apart.
        return None, f"options before the {name} {sub} action change what it acts on"
    verb = rest[0]
    if verb in _DESTRUCTIVE_ACTIONS or (name == "gh" and verb not in _GH_READ_ACTIONS):
        return None, f"{name} {sub} {verb} can only be allowed one call at a time"
    return [program, sub, verb], ""


#: What a rule written by hand may name, besides commands and hosts.
_WHOLE_TOOLS = frozenset(_TOOL_PHRASES)

_HOST = re.compile(r"^(?=.{1,253}$)[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?(?:\.[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?)*$")


def allowance_for_rule(tool: str, pattern: str) -> Allowance:
    """A standing yes written by hand (DR-050), held to the same rules as one
    given from a card: a command rule must be the leading words a command
    would be allowed by, so a hand-written rule can never cover more than
    answering a card could. Raises ``ValueError`` with the reason otherwise.
    """
    pattern = pattern.strip()
    if tool == "run_command":
        if not pattern:
            raise ValueError("name the command, for example: pytest, or npm run test")
        offer = offer_for(ApprovalRequest(tool, {"command": pattern}))
        if offer.also:
            raise ValueError("a rule covers one command; add each part of a chain on its own")
        if offer.allowance is None:
            raise ValueError(
                offer.reason
                if "one call at a time" in offer.reason
                else f"{pattern} can only be allowed one call at a time: {offer.reason}"
            )
        try:
            written = " ".join(shlex.split(_without_output_shaping(pattern)))
        except ValueError as error:
            raise ValueError(f"{pattern} could not be split into words") from error
        if offer.allowance.pattern != written:
            raise ValueError(
                f"a rule covers a command's leading words: this would be "
                f"{offer.allowance.pattern}, so write that"
            )
        return offer.allowance
    if tool == "fetch_url":
        host = pattern.lower()
        if "://" in host:
            host = urlparse(host).hostname or ""
        if not _HOST.match(host):
            raise ValueError("name a host, for example: docs.python.org")
        return Allowance(tool, host)
    if tool in _WHOLE_TOOLS:
        return Allowance(tool)
    raise ValueError(f"{tool} cannot be allowed by a rule")
