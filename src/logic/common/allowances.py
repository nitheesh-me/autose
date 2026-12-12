"""What "allow this for the rest of the session" covers (DR-048).

An approval answers one call (DR-012). Saying yes to the same kind of call
again and again teaches people to stop reading, so every adapter offers a
standing yes for the session. This module decides how wide that yes is, once,
for every adapter:

* ``run_command`` — exactly the command the person approved. Two commands are
  the same when their text is, after ``normalise``: the ends stripped, and on a
  single line, each run of spaces and tabs outside quotes made one space.
  Nothing else may differ: not an argument, not a redirect, not a trailing
  ``&``, not a part of a chain. A command whose meaning can change between
  runs, because the shell expands something in it whose result is not in the
  text itself (``$HOME``, ``*``, ``{a,b}``, ``~``, …), gets no standing yes:
  it is answered one call at a time, so a person reads every run of it.
* ``fetch_url`` — the host: "pages on docs.python.org".
* anything else (``web_search``, and the edit tools when a workspace gates
  them) — the tool, as before.

Amended 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes
used to cover every command with the same leading words, and each round of
review found another command that shared them and did something the person
never approved. Deciding from a command's words which other commands are "like
it" was given up; a standing yes is now for the command that was read.

These are text checks, not a sandbox: a script run again under an exact
allowance runs whatever the script now says, and reads outside the workspace
are left to the workspace checks of ``run_command``. Every call is still
recorded as an event.

Amended 2026-12-12 (GHSA-29vr-ww96-qrqg, DR-086): a standing yes for a command
holds only while commands run in the sandbox. Where there is none (macOS,
Windows, a kernel without user namespaces, ``sandbox.mode: off``) the shell
check is the only confinement, and it cannot recognise every command that
reaches outside the workspace; so no allowance covers a ``run_command`` call
there, and none is offered: every command is shown to the person. Rules
already saved are kept, and apply again once a sandbox is there. ``--yes``
and ``approval.auto_approve`` are not standing allowances and are unchanged.
"""

from __future__ import annotations

import re
from collections.abc import Iterable, Mapping
from dataclasses import dataclass
from typing import Any
from urllib.parse import urlparse

from . import sandbox
from .approval import ApprovalRequest

__all__ = [
    "Allowance",
    "AllowanceOffer",
    "allowance_for_rule",
    "commands_confined",
    "normalise",
    "offer_for",
    "standing_for",
]


@dataclass(frozen=True)
class Allowance:
    """A standing yes for one session: a tool, narrowed by *pattern*."""

    tool: str
    #: The command, normalised; or the host; empty for the whole tool.
    pattern: str = ""

    @property
    def key(self) -> str:
        return f"{self.tool}:{self.pattern}"

    @property
    def label(self) -> str:
        """What it covers, as a phrase: "exactly pytest -q"."""
        if self.tool == "run_command":
            return f"exactly {self.pattern}"
        if self.tool == "fetch_url":
            return f"pages on {self.pattern}"
        return _TOOL_PHRASES.get(self.tool, f"{self.tool.replace('_', ' ')} calls")

    def covers(self, request: ApprovalRequest, *, confined: bool | None = None) -> bool:
        """Whether this allowance alone covers *request*."""
        return standing_for(request, (self,), confined=confined) is self

    def to_dict(self) -> dict[str, str]:
        return {"id": self.key, "tool": self.tool, "pattern": self.pattern, "label": self.label}


@dataclass(frozen=True)
class AllowanceOffer:
    """What a standing yes for this call would cover, or why there is none."""

    allowance: Allowance | None
    #: Why only "once" is offered, when ``allowance`` is None.
    reason: str = ""

    @property
    def every(self) -> tuple[Allowance, ...]:
        """The allowance as a tuple; empty when the call can only be once."""
        return () if self.allowance is None else (self.allowance,)

    @property
    def label(self) -> str:
        return "" if self.allowance is None else self.allowance.label

    def to_dict(self) -> dict[str, object] | None:
        if self.allowance is None:
            return None
        return dict(self.allowance.to_dict())


_TOOL_PHRASES = {
    "web_search": "web searches",
    "write_file": "file writes",
    "edit_file": "file edits",
}

#: What the shell expands outside quotes, each with what it is. A command
#: holding one means something the text does not show, and can mean something
#: else on the next run: a variable or a command's output (`$`, a backtick), a
#: file-name pattern (`*`, `?`, `[`), braces (`{a,b}`), a home directory (`~`),
#: an escape (`\`), history (`!`). This is the shell's own fixed list, not a
#: list of programs or options.
_EXPANDS = {
    "$": "$ (a variable or a command's output)",
    "`": "` (a command's output)",
    "*": "* (a file-name pattern)",
    "?": "? (a file-name pattern)",
    "[": "[ (a file-name pattern)",
    "{": "{ (braces, as in {a,b})",
    "~": "~ (a home directory)",
    "\\": "\\ (an escape)",
    "!": "! (history or negation)",
}
#: What the shell still expands inside double quotes.
_EXPANDS_QUOTED = frozenset("$`\\")
#: Characters that, followed by `(`, expand outside quotes: process
#: substitution (`<(…)`, `>(…)`) and bash's extended patterns (`@(…)`, `+(…)`).
_BEFORE_PAREN = {
    "<": "<(…) (a command's output)",
    ">": ">(…) (a command's input)",
    "@": "@(…) (a file-name pattern)",
    "+": "+(…) (a file-name pattern)",
}
#: Characters that, doubled outside quotes, start something whose text the
#: shell expands or evaluates: a here-document (`<<`, whose body expands `$`,
#: `$(…)` and backticks unless its delimiter is quoted) and arithmetic (`((`,
#: in which `#` is not a comment). Both are only once, whatever follows.
_DOUBLED = {
    "<": "<< (a here-document, whose body the shell expands)",
    "(": "(( (arithmetic, which the shell evaluates)",
}
#: Characters after which a `#` starts a comment, as at the start of a word.
_WORD_BREAK = frozenset(" \t\n;&|()<>")
#: What `normalise` strips from both ends, and collapses on a single line.
_ENDS = " \t\n"
_BLANKS = " \t"


def _contexts(command: str) -> tuple[list[str], str]:
    """Where each character of *command* stands, read as the shell reads quotes
    and comments: ``""`` outside them, ``"'"`` or ``'"'`` in quotes (the quote
    marks included), ``"#"`` in a comment. Also returns the quote still open at
    the end (``""`` when none is)."""
    contexts: list[str] = []
    state = ""
    at_start = True
    for char in command:
        if state:
            contexts.append(state)
            if state == "#" and char == "\n":
                state, at_start = "", True
            elif state in "'\"" and char == state:
                state = ""
        elif char in "'\"" or (char == "#" and at_start):
            contexts.append(char)
            state, at_start = char, False
        else:
            contexts.append("")
            at_start = char in _WORD_BREAK
    return contexts, "" if state == "#" else state


def _once_reason(command: str) -> str:
    """Why *command* can only be allowed one call at a time, or ``""``: it
    expands something (a here-document and arithmetic count), or a quote in it
    is not closed."""
    contexts, still_open = _contexts(command)
    for index, (char, where) in enumerate(zip(command, contexts, strict=True)):
        what = ""
        if where == "" and char in _EXPANDS:
            what = _EXPANDS[char]
        elif where == "" and char in _BEFORE_PAREN and command[index + 1 : index + 2] == "(":
            what = _BEFORE_PAREN[char]
        elif where == "" and char in _DOUBLED and command[index + 1 : index + 2] == char:
            what = _DOUBLED[char]
        elif where == '"' and char in _EXPANDS_QUOTED:
            what = _EXPANDS[char]
        if what:
            return (
                f"it expands {what}, whose result is not in the command's text "
                "and can change from one run to the next"
            )
    if still_open:
        return "a quote in it is not closed"
    return ""


def normalise(command: str) -> str:
    """*command* as an allowance holds it: the ends stripped, and on a single
    line each run of spaces and tabs outside quotes and comments made one space.

    A command over several lines is kept as written: a newline separates
    commands, and spaces on a later line can be data.
    """
    text = command.strip(_ENDS)
    if "\n" in text:
        return text
    contexts, _still_open = _contexts(text)
    out: list[str] = []
    blank = False
    for char, where in zip(text, contexts, strict=True):
        if where == "" and char in _BLANKS:
            if not blank:
                out.append(" ")
            blank = True
        else:
            out.append(char)
            blank = False
    return "".join(out)


def commands_confined() -> bool:
    """Whether ``run_command`` runs commands in a sandbox here (DR-086): the
    person's sandbox settings, and a backend that works."""
    return sandbox.status().active


#: Why a command can only be once where there is no sandbox (DR-086, DR-048).
NO_SANDBOX_REASON = (
    "commands do not run in a sandbox here, so every command is shown to you"
)


def offer_for(request: ApprovalRequest, *, confined: bool | None = None) -> AllowanceOffer:
    """The standing yes this call could be given, or why it can only be once.

    *confined* says whether commands run in a sandbox; ``None`` asks
    :func:`commands_confined`. Without one, a ``run_command`` call is never
    offered a standing yes (GHSA-29vr-ww96-qrqg)."""
    if request.tool_name == "run_command":
        if confined is None:
            confined = commands_confined()
        if not confined:
            return AllowanceOffer(None, NO_SANDBOX_REASON)
    return _offer(request)


def _offer(request: ApprovalRequest) -> AllowanceOffer:
    """``offer_for`` from the call alone, whether or not there is a sandbox."""
    tool = request.tool_name
    if tool == "run_command":
        command = request.arguments.get("command")
        if not isinstance(command, str) or not command.strip():
            return AllowanceOffer(None, "there is no command to describe")
        if not _default_cwd(request.arguments):
            # The allowance holds the command's text only, so it is given only
            # for a call that runs where every covered call will: the
            # workspace root. `find . -delete` in `build` is not the same
            # command as in the root.
            return AllowanceOffer(
                None, "it runs in another directory (cwd), which an allowance does not hold"
            )
        reason = _once_reason(command)
        if reason:
            return AllowanceOffer(None, reason)
        return AllowanceOffer(Allowance(tool, normalise(command)))
    if tool == "fetch_url":
        url = request.arguments.get("url")
        host = urlparse(url).hostname if isinstance(url, str) else None
        if not host:
            return AllowanceOffer(None, "the address has no host")
        return AllowanceOffer(Allowance(tool, host.lower()))
    return AllowanceOffer(Allowance(tool))


def _default_cwd(arguments: Mapping[str, Any]) -> bool:
    """Whether a `run_command` call runs in the workspace root: no `cwd`, or
    `cwd` given as the tool's own default (`"."`) or empty."""
    cwd = arguments.get("cwd")
    return cwd is None or cwd in ("", ".")


def standing_for(
    request: ApprovalRequest, allowances: Iterable[Allowance], *, confined: bool | None = None
) -> Allowance | None:
    """The allowance that answers *request*, else ``None``.

    Derived from the new call by ``offer_for`` and compared as a whole (tool
    and pattern), so a call that could not be offered a standing yes is never
    covered by one, and a command is covered only by an allowance for that
    same command, normalised. Without a sandbox no allowance covers a
    ``run_command`` call (*confined* as for ``offer_for``)."""
    offered = offer_for(request, confined=confined).allowance
    if offered is None:
        return None
    have = {(item.tool, item.pattern): item for item in allowances}
    return have.get((offered.tool, offered.pattern))


#: What a rule written by hand may name, besides commands and hosts.
_WHOLE_TOOLS = frozenset(_TOOL_PHRASES)

_HOST = re.compile(r"^(?=.{1,253}$)[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?(?:\.[a-z0-9](?:[a-z0-9-]{0,61}[a-z0-9])?)*$")


def allowance_for_rule(tool: str, pattern: str) -> Allowance:
    """A standing yes written by hand (DR-050), held to the same rules as one
    given from a card: a command rule is the one command it names, so a
    hand-written rule never covers more than answering a card for that
    command would. Raises ``ValueError`` with the reason otherwise.
    """
    if tool == "run_command":
        # Stripped as `normalise` strips, so the rule is the command the
        # person named: `rm -rf build\r` stays itself rather than becoming
        # `rm -rf build`.
        pattern = pattern.strip(_ENDS)
        if not pattern:
            raise ValueError("name the command, for example: pytest -q")
        # From the text alone: a rule is kept whether or not there is a
        # sandbox now, and applies only while there is one (`standing_for`).
        offer = _offer(ApprovalRequest(tool, {"command": pattern}))
        if offer.allowance is None:
            raise ValueError(f"{pattern} can only be allowed one call at a time: {offer.reason}")
        return offer.allowance
    pattern = pattern.strip()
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
