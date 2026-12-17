"""The shared agent loop every stage is built on.

One class holds the machinery no stage should re-implement: the tool-calling
round loop, context budgeting (DR-010), the enforcement point for tool
permissions, approval and output bounding (DR-008/DR-011/DR-012), and the two
things that decide when a call ends — an *optional* round cap (unlimited by
default, DR-030) and the cancel token the person driving the run holds.

What a stage subclass supplies is only what actually differs: its system
prompt, and which tools it is entitled to. Everything else is inherited, which
is what makes "the validation stage has no edit tool" a property of one line
of configuration rather than of discipline.
"""

from __future__ import annotations

import hashlib
import inspect
import json
import posixpath
import re
from collections.abc import Callable, Generator, Iterator, Mapping, Sequence
from dataclasses import dataclass, field
from functools import partial
from typing import Any

from ..errors import MalformedToolCallError
from ..inference.base import ChatModel
from ..inference.types import CompletionResult, ToolCall, Usage
from ..limits import UNLIMITED, count_limit, describe_limit
from ..settings import DEFAULT, Default, setting
from .approval import ApprovalGate, ApprovalPolicy
from .cancel import CancelToken
from .changes import DEFAULT_MAX_SNAPSHOT_BYTES
from .context import ContextBudget, ContextMetrics
from .events import Event, EventSink, NullEventSink
from .execution import ToolExecutor, ToolResult
from .memory import AgentMemory
from .tool import Tool, ToolHandler, clone_tools, tools_schema
from .tool_output import BoundedToolOutput, FileToolOutputStore
from .toolcalls import parse_text_tool_call
from .tools import BACKGROUND_TOOL_NAMES, READ_ONLY_TOOL_NAMES
from .tools.background import NO_BACKGROUND_PROCESSES, STILL_WORKING
from .tools.shell import read_only_refusal
from .workspace import Workspace

__all__ = ["AgentResult", "AgentStream", "BaseAgent", "DEFAULT_MAX_TOOL_ROUNDS"]

#: Ceiling on tool-calling rounds inside one ``run()`` — unlimited by default
#: (DR-030). A small local model reads and searches in many more, smaller steps
#: than a frontier model does, so a fixed ceiling here stopped exactly the
#: models AutoSE targets partway through work they were doing correctly. What
#: ends a long call instead is the cancel token, which the person driving the
#: run holds. A repo that wants the old behaviour sets a number in its config.
#:
#: Distinct from DR-009's runner-level loopback cap either way: this bounds a
#: single agent call, that bounds how many times a workflow re-enters a stage.
DEFAULT_MAX_TOOL_ROUNDS = UNLIMITED

#: How many times a silent turn is nudged before the call gives up. Small
#: local models routinely finish gathering evidence and then stop without
#: writing the answer; asking for it costs one short round, whereas failing
#: the stage throws away everything they just read (DR-019).
DEFAULT_MAX_EMPTY_TURN_NUDGES = 2

#: Below this share of the estimated input, a provider's reported
#: ``prompt_tokens`` is treated as evidence the runtime silently dropped part
#: of the request rather than as tokenizer drift (DR-022).
#:
#: The local estimate deliberately runs high (three characters per token
#: against a real ~four), so a modest shortfall is expected and must not warn.
#: Losing half the request is not drift — it is a window smaller than the one
#: the runtime advertised, and the user cannot see it any other way: the
#: request is not rejected, it is truncated from the front, taking the system
#: prompt with it.
TRUNCATION_WARNING_RATIO = 0.5

#: Two nudges, because a silence before any tool call and a silence after one
#: need opposite advice. Telling a stage that has gathered nothing to stop
#: using tools is worse than saying nothing at all.
_NUDGE_AFTER_TOOLS = (
    "You stopped without producing an answer. You have already gathered what "
    "you need — do not call any more tools. Write your complete final response "
    "now, following the required format exactly."
)
_MAX_NO_CHANGE_NUDGES = 3
_NUDGE_NO_CHANGES = (
    "You have not changed any file yet, so nothing has been implemented. Stop "
    "investigating: make the changes the plan calls for now, with write_file "
    "and edit_file, starting with the first one."
)

#: Times a stage that changed code is sent back, over one call, to test its
#: work, to fix what a test showed, or to look for what its tests miss
#: (DR-087). Each is a whole round or more, so this bounds the loop; it
#: normally ends sooner, when the model has nothing left to change.
_MAX_SELF_CHECK_ROUNDS = 6
_NUDGE_UNCHECKED_WORK = (
    "You changed {files} and have run nothing since, so you do not know that it "
    "works. Test it now. If the project has tests that cover this, run them with "
    "run_command. If not, write your own in a test file: go through the request "
    "statement by statement and, for each, call your code the way a user would "
    "and assert the result the request describes, including the edge cases. "
    "Work out each expected result from the request first, by hand, before you "
    "run anything: a test that prints whatever came out, or calls it passed "
    "because nothing was raised, tests nothing. "
    "A failed test must make the command exit with an error, not just print. "
    "Running a file that only defines things tests nothing. Fix what fails and "
    "run it again. If nothing here can be run, say so and why in your final "
    "response."
)
_NUDGE_FAILED_CHECK = (
    "The last command you ran on your changes failed:\n{command}\n{output}\n"
    "Decide from the request, not from your plan, whether the code or the test is "
    "wrong: a result the request's own example shows is always right. Fix that one "
    "and run the command again. If your change did not cause this, say in your "
    "final response what failed and why."
)
_NUDGE_SATISFIED = (
    "Your last check passed: {command}\nBefore you finish, read the original "
    "request again, below, and compare it with your code and your tests:\n"
    "{request}\n\nIs there a statement no test of yours calls your code for, or an "
    "input a user could send that you did not try? Does your code handle every "
    "input of a kind, or only the examples the request names? Try some that are "
    "not in the request. Does every example in the request, copied exactly, give "
    "exactly the result shown there? Does each test compare the result with a "
    "value you worked out from the request, counting what it says to count? "
    "If something is missing, add that test, run it and fix "
    "what fails. If you are satisfied that every statement is tested and "
    "holds, change nothing and write your final response."
)
#: Added to the write of a test that had just failed, when the code it tests
#: was not changed (DR-087).
_TEST_CHANGED_NOTICE = (
    "\n\nThis test had failed, and you changed the test, not the code. What a "
    "test expects has to come from the request, never from what your code "
    "printed. For each expected value you changed, find the example or sentence "
    "in the request that gives it, and compare them character by character, "
    "spaces included. Where the request gives another value, put that value back "
    "and fix the code."
)
#: Added when the code offers names the request never gave (DR-087).
_INVENTED_NAMES_NOTICE = (
    "\n\nYou added names the request does not mention: {names}. Someone who has "
    "only read the request does not know them and will not call them. Test your "
    "code the way that person would use it, with none of these names. If it then "
    "does not do what the request says, change the code so that it does. "
    "Where the request leaves a name open, use its own plain words: a thing that "
    "has a name gets `name`, and to reset it is `reset`, not a longer name of "
    "your own."
)
#: Added when the request quotes text that nothing written or run holds.
_UNUSED_TEXTS_NOTICE = (
    "\n\nThe request gives these exact texts, and they are in neither your code "
    "nor any test you ran: {texts}. For each one, find what the request says "
    "about it, test that case, and fix your code if it does not do it."
)
#: A quoted text in the request: an exact message, key or input.
_QUOTED = re.compile(r"\"([^\"\n]{3,100})\"")
_SHOWN_TEXTS = 10
_PUBLIC_NAME = re.compile(
    r"^[ \t]*(?:export[ \t]+)?(?:default[ \t]+)?(?:async[ \t]+)?"
    r"(?:def|class|function|func(?:[ \t]*\([^)]*\))?)[ \t]+([A-Za-z]\w*)",
    re.MULTILINE,
)
#: Names listed in it.
_SHOWN_INVENTED = 8
#: How much of the request that reminder repeats.
_REQUEST_REPEATED = 4000
#: Sent when the last reminder was answered in words: the same words again
#: would get the same answer (DR-087).
_NUDGE_ACT = (
    "You answered without calling a tool, so nothing changed and this is still "
    "open:\n{open}\nReply with a tool call now. If the command itself is what "
    "fails, not your code, test another way: write a short test script to a file "
    "with write_file, then run that file with run_command."
)
#: Reminders answered in words, in a row, before the stage is let finish.
_MAX_IDLE_REMINDERS = 2

#: A shell refusing the command's own text, before any code of the model ran.
_SHELL_REFUSED = re.compile(
    r"(?:/bin/)?(?:ba|da|z)?sh: (?:line )?(?:-c: line )?\d+: .*"
    r"(?:[Ss]yntax error|unexpected|[Uu]nterminated)"
)
_SHELL_REFUSED_NOTICE = (
    "\n\nThe shell could not read this command; your code was not run. Long "
    "scripts and quotes inside `-c \"...\"` cause this. Do not send it again: "
    "write the script to a file with write_file and run the file."
)

#: Put above an answer whose code was never shown to work, and the ledger
#: status it may not claim (DR-087).
_UNPROVEN_NOTICE = (
    "AutoSE: {why}, so no requirement below is counted as implemented.\n\n"
)
_CLAIMED = re.compile(r"\[\s*(?:Implemented|Verified)\s*\]", re.IGNORECASE)

#: Which of the two wins, with the request itself: the plan is the model's own
#: summary, and one had turned a rule of the request into its opposite.
_REQUEST_WINS = (
    "\n\nThe plan and its requirements are your own summary and can be wrong. "
    "Where they and the request disagree, the request is right, its examples "
    "above all. The request says:\n{request}"
)

#: Said from the third time on, when the advice above has not helped.
_SUSPECT_TEST_LIMIT = 3
_SUSPECT_TEST_NOTICE = (
    "\n\nThis has now failed the same way {count} times, whatever you changed. "
    "The code may be right and the test wrong. Leave the code alone and check the "
    "failing test itself: run a short command that prints its exact input, how "
    "long it is, and each value your code works out from it. Then read the "
    "request: does that input really lead to the result the test expects? If the "
    "input is not what the test says it is, correct the input. If the test is "
    "right, the printed values show which line is wrong."
)

#: The lines of a test run that name a failed test or its error: pytest,
#: unittest, go, jest, and a plain traceback's last line.
_FAILURE_LINES = re.compile(
    r"^(?:(?:FAILED|ERROR|FAIL)[ :].*|\s*--- FAIL: .*|\s*\u25cf .*"
    r"|(?:E\s+)?[\w.]*(?:Error|Exception)\b.*)$",
    re.MULTILINE,
)

#: Failures alike, with the code changed in between, before the model is told
#: its changes are in the wrong place (DR-087).
_SAME_FAILURE_LIMIT = 2
_SAME_FAILURE_NOTICE = (
    "\n\nThis has now failed the same way {count} times, though you changed the "
    "code in between: the code you are changing is not what decides this result. "
    "The test environment is not at fault. Do not rewrite the file again yet. "
    "Run your code on just the failing input and find the line it really goes "
    "through: print a different word before every return and raise it could "
    "reach, starting at the top of the function. An earlier return or check that "
    "also matches this input is the usual cause. Then fix that line. If several "
    "tests fail, work on the simplest one only: run just that test, with short "
    "output, and go on to the next when it passes."
)
#: How much of the end of a failed command's output the nudge repeats.
_FAILED_CHECK_TAIL = 1500

#: Files a command cannot check: a change to one asks for no run (DR-087).
_PROSE_SUFFIXES = frozenset({".md", ".markdown", ".rst", ".txt", ".adoc"})

#: Commands that arrange files or history and say nothing about whether the
#: work is right. One does not count as having checked it (DR-087).
_NOT_A_CHECK = frozenset(
    {"git", "cd", "mkdir", "cp", "mv", "rm", "touch", "echo", "printf", "chmod", "export", "true"}
)
#: What common test runners print when a test failed. A script a model writes
#: itself often ends with exit code 0 all the same: `unittest.main(exit=False)`,
#: a runner whose result is dropped, an error it catches and prints (DR-087).
_FAILED_OUTPUT = re.compile(
    r"^FAILED \((?:failures|errors|unexpected)"  # unittest
    r"|^(?:=+ )?(?:\d+ \w+, )*[1-9]\d* (?:failed|errors?)\b"  # pytest
    r"|^(?:FAILED|ERROR) \S+(?:::|\.py)"  # pytest's summary lines
    r"|^\s*--- FAIL: |^FAIL(?:\s|$)"  # go test; jest
    r"|^Tests?:\s+[1-9]\d* failed"  # jest, vitest
    r"|^test result: FAILED"  # cargo test
    r"|^Traceback \(most recent call last\):"
    # A script's own report: "R5: FAIL - ...", "Some tests failed."
    r"|(?<!\b0 )\bFAIL(?:ED|URE|URES)?\b(?!\s*[:=]\s*0\b)"
    r"|\b[Ff]ailed:(?!\s*0\b)"  # "Test 1 Failed: 'FF'"
    r"|\b[Ff]ailed (?:due to|with|because)\b|^\s*Failed\.|[\u274c\u2717\u2718]"
    r"|\b(?:[Ss]ome|[1-9]\d*) (?:tests?|checks?|cases?) failed\b",
    re.MULTILINE,
)
#: What shows that a run compares a result with something: an assertion, or a
#: test runner, build, type checker or linter, which do it themselves.
_COMPARES = re.compile(
    r"\bassert|\bexpect\(|\bunittest\b|\bpytest\b|\b(?:self|t)\.(?:fail|Error|Fatal)"
    r"|\braise SystemExit\b|\bsys\.exit\(|\bprocess\.exit\("
    r"|\b(?:jest|vitest|mocha|ava|tox|nox|rspec|phpunit|ctest|tsc|mypy|pyright|ruff|eslint)\b"
    r"|\b(?:npm|pnpm|yarn|bun|go|cargo|dotnet|mvn|gradle|gradlew|make|lake|zig|swift|mix)\b"
    r"|\bexit [1-9]"
)
_NO_COMPARISON_NOTICE = (
    "\n\nThis ran without an error, but it compares nothing with an expected "
    "result, so it does not count as a test. Write assertions: the result the "
    "request gives for an input, worked out from the request, against what your "
    "code returns."
)
_EXIT_CODE = re.compile(r"(?:^|\n)Exit code: (-?\d+)$")

#: Files named, and told apart, when a new file has neighbours of its kind
#: the stage never opened (DR-087). 0 in the setting turns the reminder off.
_SIMILAR_FILES_SHOWN = 3
_SIMILAR_FILES_NOTICE = (
    "\n\nThis folder already holds {count} other {suffix} files (such as {names}) "
    "and you have opened none of them. Open one now and make {path} match how "
    "they import, export and register themselves."
)

_CUT_OFF_WRITE_NOTICE = (
    "Not run: your reply hit the output size limit, so this call was cut off "
    "and its content is incomplete. Nothing was written. Write the file in "
    "parts of at most ~200 lines each: the first part with write_file, every "
    "further part with write_file and append=true."
)


def _is_error_result(content: str) -> bool:
    """Whether a tool result reports that the call did nothing."""
    head = content.lstrip()[:40].lower()
    return head.startswith(("error", "refused", "not run"))


#: Retries of a round whose tool call the runtime could not parse (DR-039).
#: A model that writes one malformed call usually writes the next correctly;
#: one that keeps failing is not going to be talked out of it.
_MAX_MALFORMED_TOOL_CALLS = 3

_MALFORMED_TOOL_CALL_NUDGE = (
    "Your last reply contained a tool call the runtime could not parse: "
    "{error}. Write the tool call again with every parameter given exactly "
    "once and correctly closed, or answer without a tool call."
)
#: Added when the lost call was an edit: its list of objects, with code quoted
#: inside, is what small models get wrong (DR-039).
_MALFORMED_EDIT_ADVICE = (
    " Nothing was changed. Do not send edit_file again for this: send write_file "
    "instead, with only `path` and `content`, where `content` is the complete new "
    "text of the file, what it must keep included."
)

_NUDGE_BEFORE_TOOLS = (
    "You produced no response. Start now: use your tools to read whatever you "
    "need from the workspace, then write your complete final response in the "
    "required format."
)

#: How many times one read-only tool may be called with the *exact same*
#: arguments in one run before a repeat is refused rather than re-run. A small
#: local model that does not converge re-issues the identical call instead of
#: acting on what it already has — most visibly a `list_files`/`read_file` pair
#: repeated for dozens of rounds against a result that never changes, which
#: burns the wait DR-030 otherwise spends on genuine (if plentiful) small
#: steps. Two is generous: a second look at the same thing is routine, a third
#: is not gathering, it is stalling.
_MAX_IDENTICAL_READ_ONLY_CALLS = 2

#: How many rounds in a row may teach the model nothing new before the call
#: is ended as stalled. DR-030 removed the fixed round cap on purpose — a
#: small local model doing genuine work in many small steps must not be cut
#: off partway — so what ends a runaway call is the *absence of progress*,
#: not the length of the run.
#:
#: This is the backstop `_MAX_IDENTICAL_READ_ONLY_CALLS` cannot be: that tally
#: keys on arguments, and a model that is stalling varies its arguments
#: without varying the answer (`list_files(".")`, then `list_files("./")`).
#: Keying on the result instead makes two spellings of one question count
#: once. Six rounds: a single refused repeat is a recoverable stumble, and a
#: model that has learned nothing across six consecutive rounds is not about
#: to. Three was too eager for models that re-read while they plan or verify:
#: it cut planning short and ended validation before anything was checked.
_MAX_STALLED_ROUNDS = 6

#: Waits on a running background process that count as progress in one call:
#: 15 waits of up to two minutes each, about half an hour (DR-085). After
#: that a wait is judged like any other call.
_MAX_PATIENT_WAITS = 15

#: Argument names that hold a workspace path, and so may be normalised before
#: two calls are compared. Deliberately not `pattern`, `text`, `file_pattern`
#: or `name_pattern`: those are globs and search strings, where `a//b` and
#: `a/b` are genuinely different requests and collapsing them would refuse a
#: call the model had every reason to make.
_PATH_ARGUMENT_NAMES = frozenset({"path", "directory"})

#: What `stream_resent` says (DR-014, amended; #22): the words each Adapter shows.
_STREAM_RESENT_NOTICE = (
    "the connection dropped part-way; the text above was cut off, "
    "and the answer below replaces it"
)

_STALLED_NOTICE = (
    "{name} stopped after {rounds} rounds in a row that learned nothing new — "
    "it kept re-reading what it had already been given instead of answering"
)

#: Appended when the budget was evicting history during *some* of those rounds
#: but not all of them. The model started looping while it still had what it
#: had read, so the window is not the verdict — but it is short enough to be
#: making things worse, and saying nothing about it sends the user to change
#: the one thing that was not the whole problem.
_STALLED_WITH_EVICTION = (
    ". The context window was also too small to keep every round's evidence "
    "({evicting} of those {rounds} rounds had to discard earlier results), so "
    "raising it may help as well"
)

#: The same symptom, the opposite cause — and so the opposite advice.
#:
#: When the budget is evicting history on the very rounds that learned
#: nothing, the model did not ignore what it had been given: it no longer had
#: it. Each round dropped the previous round's tool results to fit the window,
#: so the model re-read the file it could no longer see, and the no-progress
#: guard read that as going in circles. Blaming the model here sends the user
#: to swap it, which does not help; the window is what is short.
_CONTEXT_THRASHING_NOTICE = (
    "{name} stopped after {rounds} rounds that learned nothing new, because "
    "each round dropped the evidence gathered by the one before it to fit a "
    "{limit:,}-token context window ({budget:,} tokens for messages, after "
    "tool schemas and reserved output). The model re-read what it could no "
    "longer see. Raise the served context window — this is not a model that "
    "is going in circles, it is one being made to forget."
)

#: The range header `read_file` puts on every result: `# path  (lines a-b of n)`.
_READ_RANGE_HEADER = re.compile(r"\A# (.+?)  \(lines (\d+)-(\d+) of \d+\)")

_REVERTED_FILE_NOTICE = (
    "\n\nNote: this wrote content to {path} that this stage already wrote "
    "earlier, to this file or another — you are going back and forth between "
    "fixes, or repeating an experiment. The results you got with that content "
    "still apply. Try a genuinely different approach, or leave this and move "
    "on to what remains."
)

#: Content shorter than this is common enough (an empty ``__init__.py``, a
#: one-line fixture) that writing it to a second file is not a repeat.
_MIN_COPIED_CONTENT_BYTES = 64

#: Runs of digits, collapsed when comparing written content across files.
_DIGIT_RUN = re.compile(rb"\d+")

#: Durations and clock times in command output ("Time: 2.31 s", "ok pkg
#: 0.012s", "12:04:55"), which differ between otherwise identical runs.
_ELAPSED_TIME = re.compile(
    r"\b\d+(?:\.\d+)?\s?(?:ms|s|sec|secs|seconds|m|min)\b"
    r"|\b\d{1,2}:\d{2}:\d{2}(?:\.\d+)?\b"
)

#: Any run of digits: in an error message, an id or a count (DR-084).
_ANY_NUMBER = re.compile(r"\d+")

_REPEATED_CALL_NOTICE = (
    "Refused: you already called {tool}({args}) {count} times this turn and "
    "the result cannot have changed — you have not written to the workspace "
    "since. Use what that call already returned. Do not call it again with the "
    "same arguments; either call it with different arguments, or write your "
    "answer now."
)

#: How many times one failed write may be *sent* with the exact same arguments
#: before the call is ended (DR-070). The first send runs and fails; the second
#: is refused without running; the third ends the call. A failed write changes
#: nothing, so the same arguments against the same files fail the same way, and
#: the model is told the same error each time — on qwen3:8b one Execute stage
#: sent one failing edit seven times in a row, another six times with re-reads
#: in between, and only the six-round stall guard ended it, about 1.5–2
#: minutes later.
_MAX_SENDS_OF_A_FAILED_WRITE = 3


def _is_test_file(path: str) -> bool:
    """Whether *path* is named as a test: test_x.py, x.test.ts, x_test.go, tests/x."""
    return re.search(r"(?:^|[/_.-])(?:tests?|specs?)(?:[/_.-]|$)", path.lower()) is not None


def _failure_signature(output: str) -> str:
    """What failed and how, without what differs between two runs of the same
    failure: times, line numbers, addresses, and the traceback's code, which
    changes with every edit that does not help (DR-087)."""
    named = _FAILURE_LINES.findall(output)
    text = "\n".join(dict.fromkeys(named)) if named else output
    return re.sub(r"0x[0-9a-fA-F]+|\d+", "#", text)


def _self_check_cause(
    *, code_changed: bool, unchecked: bool, failed: bool, satisfied: bool,
    denied: bool, gave_up: bool, rounds: int, limit: int,
) -> str | None:
    """Why a stage about to finish is sent back, or ``None`` to let it (DR-087).

    Code is not done because the model says so: it has to have been run, the
    run has to have passed, and the model has to have looked for what that run
    missed and changed nothing since. *denied* is a check the person refused,
    *gave_up* two reminders in a row answered without a tool call.
    """
    if not code_changed or denied or gave_up or rounds >= limit:
        return None
    if unchecked:
        return "unchecked"
    if failed:
        return "failed_check"
    return None if satisfied else "satisfied"


def _offers_rewrite(*, requires_changes: bool, write_failed: bool, offered: bool,
                    can_write: bool, stopped: bool) -> bool:
    """Whether a stuck stage is offered a full rewrite before it ends (DR-070)."""
    return requires_changes and write_failed and not offered and can_write and not stopped


def _is_check(command: str) -> bool:
    """Whether running *command* can show that changed code works (DR-087).

    Looking at files or arranging them cannot; anything else is taken to.
    """
    if read_only_refusal(command) is None:
        return False
    for segment in re.split(r"&&|\|\||[;|\n]", command):
        words = [w for w in segment.split() if not re.match(r"\w+=", w)]
        if words and words[0] not in _NOT_A_CHECK and read_only_refusal(segment) is not None:
            return True
    return False


def _may_have_changed_files(call: ToolCall, result: ToolResult) -> bool:
    """Whether a call that is neither a read nor a write may have changed files.

    Only then is the failed-write record cleared (DR-070, #58). A shell command
    that started may have; so may a background one, which keeps running while
    it is read or stopped (DR-062). A call that did not run (denied, an unknown
    tool, unparseable arguments), a `run_command` its own checks refused before
    starting anything (#121), a web call, and a background call that found no
    process changed nothing. A `run_command` that started counts even when its
    result is an error: a command that timed out ran until it was stopped.
    """
    if not (result.executed and result.started):
        return False
    if call.name == "run_command":
        return True
    return (
        call.name in BACKGROUND_TOOL_NAMES
        and not _is_error_result(result.content)
        and result.content != NO_BACKGROUND_PROCESSES
    )


_REPEATED_FAILED_WRITE_NOTICE = (
    "Refused: you already sent this exact {tool} call for {path} and it "
    "failed. No file has changed since, so it would fail the same way, and it "
    "was not run. Do not send it again: re-read the file and send a different "
    "call, replace the whole file with write_file, or move on to your next step."
)

#: Said once, instead of ending a stage that must change files, when its edits
#: to a file keep failing (DR-070): another way to make the same change.
_REWRITE_NUDGE = (
    "Your edits to {path} keep failing, so do not send edit_file for it again. "
    "Read {path} if you need to, then send write_file with path {path} and the "
    "complete new content of the file: what it must keep, and every change the "
    "plan calls for."
)

_REPEATED_FAILED_WRITE_STALL = (
    "{name} stopped after sending the same failing {tool} call for {path} "
    "{count} times"
)


def _window_bounded_handlers(
    tools: Mapping[str, Tool],
    caller_overrides: Mapping[str, ToolHandler] | None,
    allowance: int | None,
) -> dict[str, ToolHandler]:
    """Bind *allowance* to every handler that takes a ``max_chars`` bound.

    A tool that can return an unbounded amount of text — a file read, a page
    fetch — accepts a character bound so it can stop at a clean boundary and
    say where it stopped. Left at its own default, that bound is chosen with
    no knowledge of the window, and an oversized result is then truncated a
    *second* time by `BoundedToolOutput`, leaving the model two truncation
    notices naming two different recovery routes for one call.

    Bound as a keyword, so a tool that publishes ``max_chars`` in its schema
    still lets an explicit model-supplied value win: this sets the default,
    it does not overrule the request.
    """
    if allowance is None:
        return {}
    overridden = set(caller_overrides or {})
    bound: dict[str, ToolHandler] = {}
    for name, tool in tools.items():
        if name in overridden:
            # The caller configured this handler deliberately; a bound applied
            # on top would silently re-open a decision they already made.
            continue
        try:
            parameter = inspect.signature(tool.fn).parameters.get("max_chars")
        except (TypeError, ValueError):  # a builtin or C handler
            continue
        if parameter is None:
            continue
        bound[name] = partial(tool.fn, max_chars=allowance)
    return bound


class _RoundCancelled(Exception):
    """Internal signal: a stop landed mid-stream, before the round finished.

    Never escapes :meth:`BaseAgent._iterate` — it exists only to unwind
    ``_stream_round`` immediately instead of waiting for the model to finish
    the round it is mid-way through generating (DR-030).
    """


@dataclass(frozen=True)
class AgentResult:
    """The outcome of one agent call."""

    content: str
    #: ``"answered"`` when the model finished on its own; ``"round_cap"`` when
    #: a configured tool-round ceiling stopped it and *content* is a partial
    #: draft; ``"cancelled"`` when the user asked it to stop, likewise partial;
    #: ``"empty_answer"`` when it produced neither an answer nor a tool call.
    stop_reason: str = "answered"
    rounds: int = 0
    tool_calls: int = 0
    usage: Usage = field(default_factory=Usage)
    context_metrics: tuple[ContextMetrics, ...] = ()

    @property
    def complete(self) -> bool:
        return self.stop_reason == "answered"


class AgentStream:
    """An in-progress streaming run: iterate for text, then read ``result``.

    Adapters that render token-by-token consume the iterator; the finished
    :class:`AgentResult` is available afterwards without a second call.
    """

    def __init__(self, chunks: Iterator[str], holder: dict[str, AgentResult]) -> None:
        self._chunks = chunks
        self._holder = holder

    def __iter__(self) -> Iterator[str]:
        yield from self._chunks

    @property
    def result(self) -> AgentResult | None:
        """The completed result, or ``None`` while the stream is unfinished."""
        return self._holder.get("result")

    def collect(self) -> AgentResult:
        """Drain the stream, discarding the text, and return the result."""
        for _ in self._chunks:
            pass
        result = self._holder.get("result")
        assert result is not None, "stream finished without producing a result"
        return result


class BaseAgent:
    """Runs one bounded tool-calling conversation against a ``ChatModel``."""

    #: Human-readable stage name, used in emitted events.
    name: str = "agent"
    #: Whether finishing without one successful write_file/edit_file is a
    #: failure to do the job (the execute stage), not a valid answer.
    requires_changes: bool = False
    #: The person's own words, when the prompt wraps them in a plan (DR-087).
    original_request: str = ""
    #: What a stalled agent is told when asked to answer with tools removed.
    forced_answer_notice: str = _NUDGE_AFTER_TOOLS
    #: Whether a stopped call's text is kept as the answer. A stage's is not:
    #: the staged runner keeps only the artifacts of finished stages, so its
    #: `agent_cancelled` says nothing was kept (#150).
    keeps_a_stopped_reply: bool = True

    def __init__(
        self,
        *,
        model: ChatModel,
        tools: Mapping[str, Tool],
        workspace: Workspace,
        budget: ContextBudget | None = None,
        approval_gate: ApprovalGate | None = None,
        approval_policy: ApprovalPolicy | None = None,
        events: EventSink | None = None,
        tool_overrides: Mapping[str, ToolHandler] | None = None,
        bounded_output: BoundedToolOutput | None = None,
        max_tool_rounds: int | None = DEFAULT_MAX_TOOL_ROUNDS,
        max_empty_turn_nudges: int | Default | None = DEFAULT,
        cancel: CancelToken | None = None,
        name: str | None = None,
    ) -> None:
        max_empty_turn_nudges = setting(
            "agent.max_empty_turn_nudges",
            DEFAULT_MAX_EMPTY_TURN_NUDGES,
            max_empty_turn_nudges,
        )
        if name:
            self.name = name
        self._model = model
        self._workspace = workspace
        self._events = events or NullEventSink()
        self._budget = budget or ContextBudget()
        # ``None`` past this point means "no limit" for both, which is what the
        # loop below branches on (DR-030); a configured number arrives here as
        # ``-1`` or as a count, and `count_limit` resolves which it is.
        self._max_tool_rounds = count_limit(max_tool_rounds)
        self._max_empty_turn_nudges = count_limit(max_empty_turn_nudges, minimum=0)
        # A token of its own when the caller supplied none, so every check
        # below is unconditional: there is no "cancellable" and "plain" loop.
        self._cancel = cancel if cancel is not None else CancelToken()

        # DR-008: this instance owns its registry. A runner instrumenting a
        # handler patches the clone, which dies with the agent — no shared
        # global to race on, and no restoration step to forget.
        # DR-008: this instance owns its registry, so the window-derived
        # bounds below are applied to the clone and never to the catalog.
        self._tools: dict[str, Tool] = clone_tools(tools, tool_overrides)
        self._tools_schema: list[dict] = tools_schema(self._tools)

        # How much of one tool result this window can actually carry between
        # rounds. Both bounds below are read against it, because a bound wider
        # than the budget does not limit the context — it guarantees the next
        # round evicts what this one gathered, and the agent re-reads it.
        output = bounded_output or BoundedToolOutput(FileToolOutputStore(workspace))
        allowance = self._budget.tool_result_char_allowance(
            self._tools_schema, configured=output.max_chars
        )
        self._tools = clone_tools(
            self._tools, _window_bounded_handlers(self._tools, tool_overrides, allowance)
        )
        self._executor = ToolExecutor(
            self._tools,
            workspace=workspace,
            approval_gate=approval_gate,
            approval_policy=approval_policy,
            events=self._events,
            bounded_output=output.clamped(allowance),
        )

    # -- subclass surface ------------------------------------------------

    def system_prompt(self) -> str:
        """Return this stage's system prompt. Subclasses must override."""
        raise NotImplementedError(
            f"{type(self).__name__} must implement system_prompt()"
        )

    def stage_rules(self) -> str:
        """Instructions sent at the start of the first user message.

        Empty by default. A stage whose system message is shared with other
        stages puts its own rules here, after the tool list the runtime has
        already read (DR-067).
        """
        return ""

    def _with_stage_rules(self, prompt: str) -> str:
        rules = self.stage_rules()
        return f"{rules}\n\n{prompt}" if rules else prompt

    # -- introspection ---------------------------------------------------

    @property
    def tool_names(self) -> tuple[str, ...]:
        return tuple(sorted(self._tools))

    @property
    def workspace(self) -> Workspace:
        return self._workspace

    @property
    def executor(self) -> ToolExecutor:
        return self._executor

    @property
    def cancel_token(self) -> CancelToken:
        """The stop signal this call watches (DR-030)."""
        return self._cancel

    @property
    def max_tool_rounds(self) -> int | None:
        """The round ceiling in force, or ``None`` when there is none."""
        return self._max_tool_rounds

    def has_tool(self, name: str) -> bool:
        return name in self._tools

    def instrument(self, name: str, wrap: Callable[[ToolHandler], ToolHandler]) -> None:
        """Wrap one tool's handler on *this instance's* registry.

        The DR-008-sanctioned way to observe a tool: the clone is this agent's
        own, so there is no shared handler to race on and nothing to restore —
        the wrapper dies with the agent. Composing rather than replacing is
        what lets an observer (which files changed) layer over a restriction
        (where this stage may write) without either one erasing the other.
        """
        tool = self._tools.get(name)
        if tool is None:
            return
        tool.fn = wrap(tool.fn)

    # -- execution --------------------------------------------------------

    def run(
        self, prompt: str, *, session_context: Sequence[dict] | None = None
    ) -> AgentResult:
        """Run the loop to completion and return the final answer."""
        holder: dict[str, AgentResult] = {}
        for _ in self._iterate(prompt, session_context, holder, stream=False):
            pass
        return holder["result"]

    def stream(
        self, prompt: str, *, session_context: Sequence[dict] | None = None
    ) -> AgentStream:
        """Run the loop, yielding content as the model produces it."""
        holder: dict[str, AgentResult] = {}
        return AgentStream(
            self._iterate(prompt, session_context, holder, stream=True), holder
        )

    # -- the loop ----------------------------------------------------------

    def _iterate(
        self,
        prompt: str,
        session_context: Sequence[dict] | None,
        holder: dict[str, AgentResult],
        *,
        stream: bool,
    ) -> Generator[str, None, None]:
        memory = AgentMemory()
        memory.seed(self.system_prompt(), session_context)
        memory.add_user(self._with_stage_rules(prompt))

        usage = Usage()
        metrics: list[ContextMetrics] = []
        nudges = 0
        # Successful write_file / edit_file calls, and how often a stage that
        # must change files was told it had not (see `requires_changes`).
        changes_made = 0
        change_nudges = 0
        # Warn once per call: the condition persists across rounds, and
        # repeating it every round buries the round that revealed it.
        truncation_reported = False
        # How many times each (read-only tool, arguments) pair has been called
        # this run — cleared whenever a non-read-only call runs, since a write
        # or a shell command can change what a subsequent read returns.
        repeat_counts: dict[tuple[str, str], int] = {}
        # Consecutive read_file calls whose range is a single line. A model
        # that walks a file one line at a time never repeats an argument, so
        # the identical-call guard does not see it.
        one_line_streak = 0
        # Digests of the results already handed back, and how many consecutive
        # rounds have added nothing to that set. Cleared together with
        # `repeat_counts` whenever the workspace may have changed under them.
        seen_results: set[str] = set()
        # Line ranges of each file already handed back, cleared with
        # `seen_results`. A model that has read a whole file and then walks it
        # again ten lines at a time never repeats an argument or a result, so
        # neither guard above sees it: one run re-read a 450-line file in
        # 120 slices for 30 minutes of Plan. A read whose lines were all
        # returned before is not progress.
        read_coverage: dict[str, list[tuple[int, int]]] = {}
        # Digests of every version each written file has had this run. A model
        # alternating between two fixes keeps editing — each write a real
        # change, so never a stall — while getting nowhere: one Execute stage
        # flipped a test fixture between the same two versions for 20 minutes.
        file_versions: dict[str, set[str]] = {}
        # Digests of every non-trivial content written to any path. One
        # Validate stage copied the same check script into t1/, t2/, ... t23/
        # and ran it each time for 16 minutes: every write a new path, so
        # never a revert, and every write cleared the tallies that would have
        # seen the identical output. A copy of content already written
        # teaches nothing either.
        written_contents: dict[str, str] = {}
        # Names of copies, mapped to the file each copies. A command run on a
        # copy prints the copy's name — one Validate stage wrote one debug
        # script as check_debug42 ... check_debug65 and ran each, and the
        # file name in jest's output made every run look like new evidence.
        # Output is compared with each copy's name put back to the original's.
        copy_names: dict[str, str] = {}
        # How many times each failed write (keyed like `repeat_counts`) has
        # been sent since it failed. Cleared whenever a write succeeds or a
        # shell command runs, since either may change what the same write
        # would now do (DR-070).
        failed_writes: dict[tuple[str, str], int] = {}
        # What the target file of each failed write held when it failed. A
        # command left running in the background (DR-062) can rewrite it with
        # no call in between, so a resend is refused only while the file still
        # holds this (#120).
        failed_on: dict[tuple[str, str], str] = {}
        # Code files changed since a command last checked them, and the last
        # check that failed, as (command, output) (DR-087).
        unchecked: list[str] = []
        failed_check: tuple[str, str] | None = None
        last_check = ""
        # The last failed check with its numbers taken out, and how often it
        # has come back after the code changed.
        failure_seen = ""
        same_failures = 0
        changed_since_check = False
        check_rounds = 0
        code_changed = False
        # Whether code other than tests was written since the last check.
        code_since_failure = False
        # What each code file held before this call first wrote it.
        originals: dict[str, str] = {}
        # The commands run, whose text holds the tests written inside them.
        tried: list[str] = []
        # Asked what its tests miss, and no code changed since.
        satisfied = False
        check_denied = False
        # Tool calls made when the last reminder was sent, and how many
        # reminders in a row were answered without one.
        calls_at_reminder = -1
        idle_reminders = 0
        opened: set[str] = set()
        reminded: set[str] = set()
        stalled_rounds = 0
        asked_to_rewrite = False
        last_failed_path = "the file"
        patient_waits = 0
        # How many of the current no-progress rounds were also rounds the
        # budget had to drop history from. When the two counts agree, the
        # "learned nothing new" the guard measured is eviction, not a loop —
        # a different diagnosis, and a different fix.
        evicting_rounds = 0
        last_metrics: ContextMetrics | None = None
        malformed_calls = 0
        # Rounds counted against `max_tool_rounds`. A round whose reply was
        # malformed is not one of them: DR-039 runs the next round in the same
        # call, so the last round a limit allows is not spent on a reply that
        # was thrown away. Those retries have their own bound (#124).
        counted_rounds = 0

        while self._max_tool_rounds is None or counted_rounds < self._max_tool_rounds:
            counted_rounds += 1
            if self._cancel.requested:
                # Checked before the round rather than after it, so a stop
                # asked for while a round was running costs no further
                # inference — and whatever the model had already written is
                # returned instead of discarded (DR-030).
                holder["result"] = self._cancelled(memory, usage, metrics)
                return

            round_number = memory.begin_round()
            prepared = self._budget.prepare(
                memory.messages, self._tools_schema, request_index=memory.request_index
            )
            if prepared.metrics is not None:
                metrics.append(prepared.metrics)
                last_metrics = prepared.metrics
                if prepared.metrics.dropped_message_count:
                    evicting_rounds += 1

            try:
                if stream:
                    try:
                        completion = yield from self._stream_round(prepared.messages)
                    except _RoundCancelled:
                        # The round itself is abandoned, not folded into
                        # history: `memory` has not seen this round's
                        # (incomplete) content, so the cancelled result falls
                        # back to the last complete round instead of a sentence
                        # cut off mid-word (DR-030).
                        holder["result"] = self._cancelled(memory, usage, metrics)
                        return
                else:
                    completion = self._model.complete(
                        prepared.messages,
                        tools=self._tools_schema,
                        max_output_tokens=self._budget.max_output_tokens,
                    )
            except MalformedToolCallError as exc:
                # DR-039: one bad generation, not a broken connection. Say what
                # was wrong and ask again in this call, keeping what the stage
                # has gathered; only a model that keeps failing ends the stage.
                if malformed_calls >= setting(
                    "agent.max_malformed_tool_calls", _MAX_MALFORMED_TOOL_CALLS
                ):
                    raise
                malformed_calls += 1
                detail = " ".join(str(exc).split())[:240]
                advice = (
                    _MALFORMED_EDIT_ADVICE
                    if "edit_file" in detail and self.has_tool("write_file")
                    else ""
                )
                memory.add_user(_MALFORMED_TOOL_CALL_NUDGE.format(error=detail) + advice)
                self._emit(
                    "tool_call_malformed",
                    detail,
                    stage=self.name,
                    round=round_number,
                    attempt=malformed_calls,
                    # In words for the person; empty when the runtime's own
                    # error is all there is (#110).
                    reason=exc.reason,
                )
                counted_rounds -= 1
                continue
            # The limit is on failures in a row: a long stage that recovers
            # each time is making progress (DR-039).
            malformed_calls = 0
            usage = _add_usage(usage, completion.usage)
            # Per-round usage, so an adapter can show tokens and context fill
            # while a stage is still running rather than only when it ends
            # (DR-033). The estimate is the budget's own figure, which is the
            # only one available from a runtime that reports no usage at all.
            self._emit(
                "round_usage",
                stage=self.name,
                round=round_number,
                prompt_tokens=completion.usage.prompt_tokens,
                completion_tokens=completion.usage.completion_tokens,
                estimated_input_tokens=(
                    prepared.metrics.estimated_input_tokens
                    if prepared.metrics is not None
                    else 0
                ),
                context_limit=(
                    prepared.metrics.context_limit
                    if prepared.metrics is not None
                    else None
                ),
            )

            if not truncation_reported and _looks_truncated(
                prepared.metrics, completion.usage
            ):
                truncation_reported = True
                # `_looks_truncated` returns False for absent metrics, so
                # reaching here proves they exist. Bound to a local so that is
                # a fact the reader and the type checker share.
                metrics_now = prepared.metrics
                assert metrics_now is not None
                self._emit(
                    "context_truncated_by_runtime",
                    (
                        "the runtime processed far fewer input tokens than were "
                        "sent — it is serving a smaller context window than it "
                        "reported, and silently dropped the earliest messages "
                        "(which include the system prompt)"
                    ),
                    estimated_input_tokens=metrics_now.estimated_input_tokens,
                    reported_prompt_tokens=completion.usage.prompt_tokens,
                    context_limit=metrics_now.context_limit,
                )

            if completion.reasoning and not stream:
                # Chain of thought is telemetry, not the answer: it reaches
                # Adapters as an event so they may render it distinctly, and
                # it never joins the answer text or the message history
                # (DR-016).
                self._emit(
                    "agent_reasoning",
                    completion.reasoning,
                    stage=self.name,
                    round=round_number,
                )

            completion = self._recover_text_tool_call(completion)
            if not completion.has_tool_calls:
                # A silent turn cut off by the output cap had no room to answer;
                # asking again would fail the same way, so it is not nudged and
                # ends output_budget_exhausted, draft or not (DR-019, #20).
                out_of_room = completion.is_empty and completion.finish_reason == "length"
                if (
                    completion.is_empty
                    and not out_of_room
                    and not memory.last_content
                    and (
                        # `None` is DR-030's "no limit"; comparing against it
                        # would raise rather than nudge forever.
                        self._max_empty_turn_nudges is None
                        or nudges < self._max_empty_turn_nudges
                    )
                ):
                    # The model gathered evidence and then went quiet. Ask for
                    # the answer *in this call*, so the tool results it just
                    # collected are still in context — restarting the stage
                    # would discard them and repeat the same dead end (DR-019).
                    nudges += 1
                    gathered = memory.tool_call_count > 0
                    memory.add_user(
                        _NUDGE_AFTER_TOOLS if gathered else _NUDGE_BEFORE_TOOLS
                    )
                    self._emit(
                        "agent_nudged",
                        "asked to continue" if not gathered else "asked for the final answer",
                        stage=self.name,
                        cause="quiet",
                        attempt=nudges,
                        gathered_evidence=gathered,
                        finish_reason=completion.finish_reason,
                    )
                    continue

                if (
                    self.requires_changes
                    and not out_of_room
                    # An empty turn is DR-019's case, bounded by its two nudges
                    # above: a model that has said nothing is not asked to make
                    # the changes on top of them (#21).
                    and not completion.is_empty
                    and changes_made == 0
                    and change_nudges
                    < setting("agent.max_no_change_nudges", _MAX_NO_CHANGE_NUDGES)
                ):
                    # A stage whose job is to change files is about to finish
                    # having changed none. An execute stage once spent half an
                    # hour reading and searching, then reported completion
                    # with nothing written.
                    change_nudges += 1
                    if completion.content:
                        memory.add_assistant(completion.to_message())
                    memory.add_user(_NUDGE_NO_CHANGES)
                    self._emit(
                        "agent_nudged",
                        "asked to make the changes; none were made",
                        stage=self.name,
                        cause="no_changes",
                        attempt=change_nudges,
                    )
                    continue

                cause = None
                if (
                    self.requires_changes
                    and not out_of_room
                    and not completion.is_empty
                    and self.has_tool("run_command")
                ):
                    cause = _self_check_cause(
                        code_changed=code_changed,
                        unchecked=bool(unchecked),
                        failed=failed_check is not None,
                        satisfied=satisfied,
                        denied=check_denied,
                        gave_up=idle_reminders >= _MAX_IDLE_REMINDERS
                        and memory.tool_call_count == calls_at_reminder,
                        rounds=check_rounds,
                        limit=setting("agent.max_self_check_rounds", _MAX_SELF_CHECK_ROUNDS),
                    )
                if cause is not None:
                    check_rounds += 1
                    memory.add_assistant(completion.to_message())
                    if cause == "unchecked":
                        said = "asked to test what it changed"
                        ask = _NUDGE_UNCHECKED_WORK.format(files=", ".join(unchecked[:5]))
                    elif failed_check is not None:
                        said = "asked to fix what its test showed"
                        ask = _NUDGE_FAILED_CHECK.format(
                            command=failed_check[0],
                            output=failed_check[1][-_FAILED_CHECK_TAIL:],
                        )
                    else:
                        satisfied = True
                        said = "asked whether its tests miss anything"
                        ask = _NUDGE_SATISFIED.format(
                            command=last_check,
                            request=(self.original_request or prompt)[:_REQUEST_REPEATED],
                        )
                        invented = self._invented_names(
                            originals, self.original_request or prompt
                        )
                        unused = self._unused_texts(
                            originals, tried, self.original_request or prompt
                        )
                        if unused:
                            ask += _UNUSED_TEXTS_NOTICE.format(
                                texts="; ".join(f'"{text}"' for text in unused)
                            )
                        if invented:
                            ask += _INVENTED_NAMES_NOTICE.format(
                                names=", ".join(invented[:_SHOWN_INVENTED])
                            )
                    if cause == "satisfied":
                        idle_reminders = 0
                    elif memory.tool_call_count == calls_at_reminder:
                        idle_reminders += 1
                        ask = _NUDGE_ACT.format(open=ask)
                    else:
                        idle_reminders = 0
                    calls_at_reminder = memory.tool_call_count
                    memory.add_user(ask)
                    self._emit(
                        "agent_nudged",
                        said,
                        stage=self.name,
                        cause=cause,
                        attempt=check_rounds,
                    )
                    continue

                # Blank means empty here, as in is_empty and last_content:
                # a turn of just "\n" after a draft answers with the draft,
                # not with "\n" reported as a successful answer (DR-016, #19).
                final = (
                    completion.content
                    if completion.content.strip()
                    else memory.last_content
                )
                if check_rounds and not check_denied:
                    final = self._without_unproven_claims(final, unchecked, failed_check)
                holder["result"] = AgentResult(
                    content=final,
                    stop_reason=self._final_stop_reason(completion, memory),
                    rounds=round_number,
                    tool_calls=memory.tool_call_count,
                    usage=usage,
                    context_metrics=tuple(metrics),
                )
                return

            memory.add_assistant(completion.to_message())
            # A reply that used its whole output budget was cut off, wherever
            # the provider says it stopped (vLLM reports "tool_calls" for a
            # truncated tool call).
            cap = self._budget.max_output_tokens
            hit_output_cap = completion.finish_reason == "length" or bool(
                cap and completion.usage.completion_tokens >= cap
            )
            # Whether this round taught the model anything it did not already
            # have. A round of refused repeats and re-reads leaves it False.
            progressed = False
            # Set when a failed write is sent for the last allowed time; the
            # call then ends as stalled after this round (DR-070).
            repeated_write_stop: str | None = None
            for call in completion.tool_calls:
                if self._cancel.requested:
                    # Stop between calls, never mid-call. The ones not reached
                    # are answered but not counted: the transcript stays
                    # well-formed (an assistant turn whose `tool_calls` went
                    # unanswered is a request most providers reject), while the
                    # tally still reports only what actually ran.
                    memory.add_skipped_tool_result(
                        call.id,
                        "Not run — the time budget ran out."
                        if self._cancel.cause == "time_budget"
                        else "Not run — you asked AutoSE to stop.",
                    )
                    continue
                if call.name in ("write_file", "edit_file") and hit_output_cap:
                    # The reply used its whole output budget, so this call's
                    # arguments were cut off: running it would write a
                    # truncated file. Models answered a silently dropped write
                    # by resending it, at 8K tokens a time, indefinitely.
                    memory.add_tool_result(call.id, _CUT_OFF_WRITE_NOTICE)
                    continue
                if call.name not in READ_ONLY_TOOL_NAMES and call.name not in (
                    "write_file",
                    "edit_file",
                ):
                    # A shell command can change state, but most re-runs do
                    # not, and the model loops on them like on reads: one run
                    # sent `python -c "import httpx; print(httpx.__file__)"`
                    # 721 times. Repeats are capped like a read's, and a run
                    # counts as progress only when its output is new.
                    # Waiting on a background process is the exception: the
                    # same call is how a long command is waited for, and its
                    # result changes as the command runs; the no-progress
                    # guard still ends a wait that never sees anything new
                    # (DR-085).
                    repeated = (
                        None
                        if call.name == "process_output"
                        else self._check_repeated_call(call, repeat_counts)
                    )
                    if repeated is not None:
                        memory.add_tool_result(call.id, repeated)
                        continue
                    result = self._executor.execute(call)
                    command = str(call.arguments.get("command") or "")
                    notice = ""
                    if result.started:
                        tried.append(command)
                    if call.name == "run_command" and _SHELL_REFUSED.search(result.content):
                        notice = _SHELL_REFUSED_NOTICE
                    if (
                        call.name == "run_command"
                        and not result.approved
                        and _is_check(command)
                    ):
                        # The person said no to running it: not asked again.
                        check_denied = True
                    elif (
                        call.name == "run_command"
                        and result.started
                        and _is_check(command)
                    ):
                        # One still running, or stopped at its time limit, has
                        # no exit code; it was run, so it is not asked for again.
                        compared = self._compares(command, originals)
                        if compared:
                            unchecked.clear()
                            last_check = command
                        code_since_failure = False
                        code = _EXIT_CODE.search(result.content)
                        failed = code is not None and (
                            code.group(1) != "0"
                            or _FAILED_OUTPUT.search(result.content) is not None
                        )
                        if failed:
                            # Run and seen to fail: that is what is open now.
                            unchecked.clear()
                        elif not compared and code is not None:
                            notice = _NO_COMPARISON_NOTICE
                        if failed or compared:
                            failed_check = (command, result.content) if failed else None
                        failure = _failure_signature(result.content) if failed else ""
                        if failure and failure == failure_seen:
                            same_failures += changed_since_check
                        else:
                            same_failures = 1 if failed else 0
                        failure_seen, changed_since_check = failure, False
                        if self.requires_changes and same_failures >= _SAME_FAILURE_LIMIT:
                            notice = (
                                _SUSPECT_TEST_NOTICE
                                if same_failures >= _SUSPECT_TEST_LIMIT
                                else _SAME_FAILURE_NOTICE
                            ).format(count=same_failures) + _REQUEST_WINS.format(
                                request=(self.original_request or prompt)[
                                    :_REQUEST_REPEATED
                                ]
                            )
                            self._emit(
                                "agent_nudged",
                                "told its changes are not where this failure comes from",
                                stage=self.name,
                                cause="same_failure",
                                attempt=same_failures,
                            )
                    memory.add_tool_result(call.id, result.content + notice)
                    # A command may have changed the files a failed write
                    # targets, so the same write could now succeed.
                    if _may_have_changed_files(call, result):
                        failed_writes.clear()
                        failed_on.clear()
                    if self._is_new_evidence(
                        call, result.content, seen_results, copy_names
                    ):
                        progressed = True
                    elif (
                        call.name == "process_output"
                        and STILL_WORKING in result.content
                        and patient_waits
                        < setting("agent.max_patient_waits", _MAX_PATIENT_WAITS)
                    ):
                        # Waiting on a slow command is not re-reading.
                        patient_waits += 1
                        progressed = True
                    continue
                if call.name not in READ_ONLY_TOOL_NAMES:
                    write_key = self._repeat_key(call)
                    sends = failed_writes.get(write_key, 0) if write_key else 0
                    if (
                        write_key is not None
                        and sends
                        and failed_on.get(write_key) != self._file_state(call)
                    ):
                        # The file is not what the write failed against, so
                        # it may now succeed: run it, as a first send (#120).
                        del failed_writes[write_key]
                        failed_on.pop(write_key, None)
                        sends = 0
                    if sends:
                        # The same arguments against unchanged files: running
                        # it again can only return the same error.
                        sends += 1
                        assert write_key is not None  # narrowed by `sends`
                        failed_writes[write_key] = sends
                        path = call.arguments.get("path", "")
                        self._emit(
                            "tool_call_repeated",
                            f"refused a repeat of a failed {call.name} on {path}",
                            stage=self.name,
                            tool=call.name,
                            path=path,
                            count=sends,
                        )
                        memory.add_tool_result(
                            call.id,
                            _REPEATED_FAILED_WRITE_NOTICE.format(
                                tool=call.name, path=path
                            ),
                        )
                        if sends >= setting(
                            "agent.max_sends_of_a_failed_write",
                            _MAX_SENDS_OF_A_FAILED_WRITE,
                        ):
                            repeated_write_stop = _REPEATED_FAILED_WRITE_STALL.format(
                                name=self.name, tool=call.name, path=path, count=sends
                            )
                        continue
                    # Read before the call, so a file a background command
                    # rewrites while it runs is not taken for the one it
                    # failed against (#120).
                    state = self._file_state(call)
                    written = posixpath.normpath(str(call.arguments.get("path") or ""))
                    if self.requires_changes and written not in originals:
                        originals[written] = self._text_of(written)
                    result = self._executor.execute(call)
                    if (
                        result.executed
                        and not _is_error_result(result.content)
                        and self._is_revert(
                            call, file_versions, written_contents, copy_names
                        )
                    ):
                        # Back to a version this run already had: whatever was
                        # learned at that version still holds, so the tallies
                        # stand and this is not progress.
                        memory.add_tool_result(
                            call.id,
                            result.content + _REVERTED_FILE_NOTICE.format(
                                path=call.arguments.get("path", "")
                            ),
                        )
                        changes_made += 1
                        if self._note_unchecked(call, unchecked):
                            code_changed, satisfied = True, False
                            changed_since_check = True
                        failed_writes.clear()
                        failed_on.clear()
                        continue
                    wrote = result.executed and not _is_error_result(result.content)
                    notice = self._similar_files_notice(
                        call, result, state, opened, reminded
                    )
                    if self.requires_changes and wrote:
                        if not _is_test_file(written):
                            code_since_failure = True
                        elif failed_check is not None and not code_since_failure:
                            notice += _TEST_CHANGED_NOTICE
                            self._emit(
                                "agent_nudged",
                                f"told to check {written} against the request, not the code",
                                stage=self.name,
                                cause="test_changed",
                                attempt=1,
                            )
                    memory.add_tool_result(call.id, result.content + notice)
                    if not result.executed or _is_error_result(result.content):
                        # Nothing changed, so the tallies stand, and the same
                        # failure again is no progress. Clearing them on every
                        # mutating call let a model resend a failing write
                        # hundreds of times without tripping the stall guard.
                        # A write the person denied did not run either: it is
                        # no change, and the failed writes it follows would
                        # fail the same way, so their record stands (#58,
                        # #119). It is not recorded itself (DR-070).
                        if write_key is not None and _is_error_result(result.content):
                            failed_writes[write_key] = 1
                            last_failed_path = str(call.arguments.get("path") or "the file")
                            failed_on[write_key] = state
                        # A denial names only the path, so two different
                        # writes the person declined read the same: one is
                        # new when its arguments are.
                        evidence = (
                            result.content
                            if result.executed
                            else f"{result.content}\n{write_key}"
                        )
                        if self._is_new_evidence(call, evidence, seen_results):
                            progressed = True
                        continue
                    changes_made += 1
                    if self._note_unchecked(call, unchecked):
                        code_changed, satisfied = True, False
                        changed_since_check = True
                    failed_writes.clear()
                    failed_on.clear()
                    # State may just have changed under whatever a read-only
                    # call returned earlier, so neither its repeat count nor
                    # its result is evidence of stalling any more.
                    repeat_counts.clear()
                    seen_results.clear()
                    read_coverage.clear()
                    one_line_streak = 0
                    progressed = True
                    continue
                if call.name == "read_file":
                    opened.add(posixpath.normpath(str(call.arguments.get("path") or "")))
                repeated = self._check_repeated_call(call, repeat_counts)
                if repeated is not None:
                    memory.add_tool_result(call.id, repeated)
                    continue
                if self._is_one_line_read(call):
                    one_line_streak += 1
                    if one_line_streak > 3:
                        memory.add_tool_result(
                            call.id,
                            "Refused: do not read a file one line at a time. "
                            "Request a range of at least 50 lines, or write "
                            "your answer now.",
                        )
                        continue
                elif call.name == "read_file":
                    one_line_streak = 0
                result = self._executor.execute(call)
                memory.add_tool_result(call.id, result.content)
                if call.name == "read_file" and not self._adds_read_coverage(
                    result.content, read_coverage
                ):
                    continue
                if self._is_new_evidence(call, result.content, seen_results):
                    progressed = True

            if repeated_write_stop is None:
                if progressed:
                    stalled_rounds = 0
                    evicting_rounds = 0
                    continue
                stalled_rounds += 1
                if stalled_rounds < setting(
                    "agent.max_stalled_rounds", _MAX_STALLED_ROUNDS
                ):
                    continue
            if _offers_rewrite(
                requires_changes=self.requires_changes,
                write_failed=bool(failed_writes),
                offered=asked_to_rewrite,
                can_write=self.has_tool("write_file"),
                stopped=self._cancel.requested,
            ):
                # Stuck on an edit, not on the task: offer the other way to
                # make the change once before giving up on it (DR-070).
                asked_to_rewrite = True
                stalled_rounds = evicting_rounds = 0
                path = last_failed_path
                memory.add_user(_REWRITE_NUDGE.format(path=path))
                self._emit(
                    "agent_nudged",
                    f"asked to rewrite {path}; its edits kept failing",
                    stage=self.name,
                    cause="failed_edits",
                    attempt=1,
                )
                continue
            # Unlimited rounds (DR-030) means nothing else would ever end this
            # call: the model is answering every refusal with another call the
            # refusal already covered. Surface what it has rather than spend
            # the user's machine on a round that cannot differ from the last.
            # A failed write sent a third time is the same loop, seen sooner:
            # its cause is the model, not the window (DR-070).
            thrashing = (
                repeated_write_stop is None
                and evicting_rounds >= stalled_rounds
                and last_metrics is not None
                and last_metrics.context_limit is not None
            )
            if thrashing:
                assert last_metrics is not None  # narrowed by `thrashing`
                self._emit(
                    "agent_context_thrashing",
                    _CONTEXT_THRASHING_NOTICE.format(
                        name=self.name,
                        rounds=stalled_rounds,
                        limit=last_metrics.context_limit or 0,
                        budget=last_metrics.message_budget or 0,
                    ),
                    stage=self.name,
                    round=round_number,
                    stalled_rounds=stalled_rounds,
                    context_limit=last_metrics.context_limit,
                    message_budget=last_metrics.message_budget,
                    estimated_tool_schema_tokens=(
                        last_metrics.estimated_tool_schema_tokens
                    ),
                    reserved_output_tokens=last_metrics.reserved_output_tokens,
                )
            elif repeated_write_stop is not None:
                self._emit(
                    "agent_stalled",
                    repeated_write_stop,
                    stage=self.name,
                    round=round_number,
                    stalled_rounds=stalled_rounds,
                    evicting_rounds=evicting_rounds,
                )
            else:
                notice = _STALLED_NOTICE.format(
                    name=self.name, rounds=stalled_rounds
                )
                if evicting_rounds:
                    notice += _STALLED_WITH_EVICTION.format(
                        evicting=evicting_rounds, rounds=stalled_rounds
                    )
                self._emit(
                    "agent_stalled",
                    notice,
                    stage=self.name,
                    round=round_number,
                    stalled_rounds=stalled_rounds,
                    evicting_rounds=evicting_rounds,
                )
            # Before giving up, ask once for the answer with the tools taken
            # away. A stalled stage used to end incomplete and be retried from
            # scratch, which discarded everything it had read and walked into
            # the same loop again; with no tool to call, the only possible
            # reply is the answer, written from what it already gathered.
            if self._cancel.requested:
                # A stop asked for during the stalled rounds: no further
                # inference, and not a finished answer (DR-030).
                holder["result"] = self._cancelled(memory, usage, metrics)
                return
            forced, usage, out_of_room = self._answer_without_tools(
                memory, usage, cause="context_thrashing" if thrashing else "stalled"
            )
            if forced is not None:
                holder["result"] = AgentResult(
                    content=forced.content,
                    stop_reason="answered",
                    rounds=round_number,
                    tool_calls=memory.tool_call_count,
                    usage=usage,
                    context_metrics=tuple(metrics),
                )
                return
            holder["result"] = AgentResult(
                content=memory.last_content,
                # The forced answer was cut off by the output cap: that is
                # what ended the call, not the stall (DR-019, #20).
                stop_reason=(
                    "output_budget_exhausted"
                    if out_of_room
                    else "context_thrashing" if thrashing else "stalled"
                ),
                rounds=round_number,
                tool_calls=memory.tool_call_count,
                usage=usage,
                context_metrics=tuple(metrics),
            )
            return

        # A configured round budget ran out — unreachable when rounds are
        # unlimited, which is the default (DR-030). Surface whatever the model
        # has already drafted rather than paying for another round it is
        # unlikely to finish, and say plainly it is not a completed answer.
        self._emit(
            "agent_round_cap_reached",
            f"{self.name} stopped after "
            f"{describe_limit(self._max_tool_rounds)} tool rounds",
            stage=self.name,
            max_tool_rounds=self._max_tool_rounds,
        )
        holder["result"] = AgentResult(
            content=memory.last_content,
            stop_reason="round_cap",
            rounds=memory.round_count,
            tool_calls=memory.tool_call_count,
            usage=usage,
            context_metrics=tuple(metrics),
        )

    def _cancelled(
        self,
        memory: AgentMemory,
        usage: Usage,
        metrics: list[ContextMetrics],
    ) -> AgentResult:
        """The partial result of a call the user stopped (DR-030), or that a
        time budget stopped in the middle of a stage (DR-009, #4): then
        *cause* is ``"time_budget"`` and the reason says so, and an Adapter
        words the line from the reason."""
        # Read once: the event's message, reason and cause must agree (#4).
        reason, cause = self._cancel.reason, self._cancel.cause
        self._emit(
            "agent_cancelled",
            reason or f"{self.name} stopped at your request",
            stage=self.name,
            reason=reason,
            cause=cause,
            rounds=memory.round_count,
            tool_calls=memory.tool_call_count,
            # Whether there is a reply to keep: a round the stop cut short is
            # not, so a one-round reply stopped mid-stream keeps none (#150);
            # nor does a stage, whose runner drops a stopped stage's text.
            kept=self.keeps_a_stopped_reply and bool(memory.last_content.strip()),
        )
        return AgentResult(
            content=memory.last_content,
            stop_reason="cancelled",
            rounds=memory.round_count,
            tool_calls=memory.tool_call_count,
            usage=usage,
            context_metrics=tuple(metrics),
        )

    def _check_repeated_call(
        self, call: ToolCall, repeat_counts: dict[tuple[str, str], int]
    ) -> str | None:
        """Refuse a read-only call repeated past DR-030's stalling threshold.

        Returns the tool-result text to hand back in place of running the
        call again, or ``None`` when this call should run as normal.
        """
        key = self._repeat_key(call)
        if key is None:
            # Arguments that cannot be serialised deterministically cannot be
            # compared for repetition either — let the call through.
            return None
        count = repeat_counts.get(key, 0) + 1
        repeat_counts[key] = count
        if count <= setting(
            "agent.max_identical_read_only_calls", _MAX_IDENTICAL_READ_ONLY_CALLS
        ):
            return None
        args = ", ".join(f"{k}={v!r}" for k, v in call.arguments.items())
        self._emit(
            "tool_call_repeated",
            f"refused a repeat of {call.name}({args})",
            stage=self.name,
            tool=call.name,
            arguments=dict(call.arguments),
            count=count,
        )
        return _REPEATED_CALL_NOTICE.format(tool=call.name, args=args, count=count)

    @staticmethod
    def _repeat_key(call: ToolCall) -> tuple[str, str] | None:
        """A key under which two spellings of one call compare equal.

        Path arguments are normalised first, because they are the ones a model
        varies without meaning anything by it: `"."`, `"./"`, `""` and `"./."`
        are all the workspace root, and a tally that treats them as four
        different calls never reaches its threshold.
        """
        try:
            normalised = {
                name: _normalise_path(value)
                if name in _PATH_ARGUMENT_NAMES and isinstance(value, str)
                else value
                for name, value in call.arguments.items()
            }
            return (call.name, json.dumps(normalised, sort_keys=True, default=str))
        except TypeError:
            return None

    @staticmethod
    def _is_one_line_read(call: ToolCall) -> bool:
        """True when read_file asks for exactly one line."""
        if call.name != "read_file":
            return False
        start = call.arguments.get("start_line")
        end = call.arguments.get("end_line")
        if start is None or end is None:
            return False
        try:
            return int(end) == int(start)
        except (TypeError, ValueError):
            return False

    def _text_of(self, path: str) -> str:
        """A workspace file's text; "" when there is none to read."""
        try:
            target = self._workspace.resolve(path)
            if not target.is_file() or target.stat().st_size > DEFAULT_MAX_SNAPSHOT_BYTES:
                return ""
            return target.read_text(encoding="utf-8", errors="replace")
        except Exception:  # noqa: BLE001 - only a reminder depends on it
            return ""

    def _compares(self, command: str, written: Mapping[str, str]) -> bool:
        """Whether *command*, or a file of this call's that it names, compares
        a result with an expected one (DR-087)."""
        if _COMPARES.search(command):
            return True
        stems = {
            path: posixpath.splitext(posixpath.basename(path))[0] for path in written
        }
        named = [
            path for path, stem in stems.items()
            if stem and re.search(rf"\b{re.escape(stem)}\b", command)
        ]
        if not named:
            # A script of the project's own: what it does is not known here.
            return not re.search(r"(?:^|\s)-c\s", command)
        return any(_COMPARES.search(self._text_of(path)) for path in named)

    def _unused_texts(
        self, originals: Mapping[str, str], tried: Sequence[str], request: str
    ) -> list[str]:
        """Texts the request quotes that no file this call wrote, and no
        command it ran, contains (DR-087)."""
        seen = "\n".join([*(self._text_of(path) for path in originals), *tried])
        # Not in a comment: one run wrote the right result there and tested
        # for another.
        seen = re.sub(r"(?:#|//).*", "", seen)
        quoted = dict.fromkeys(text.strip() for text in _QUOTED.findall(request))
        return [text for text in quoted if text and text not in seen][:_SHOWN_TEXTS]

    def _invented_names(self, originals: Mapping[str, str], request: str) -> list[str]:
        """Public functions and classes this call added to non-test files that
        neither the request nor the file it started from mentions (DR-087)."""
        found: dict[str, None] = {}
        for path, before in originals.items():
            if _is_test_file(path):
                continue
            known = set(re.findall(r"\w+", request + " " + before))
            for name in _PUBLIC_NAME.findall(self._text_of(path)):
                if name not in known:
                    found.setdefault(name)
        return list(found)

    @staticmethod
    def _without_unproven_claims(
        answer: str, unchecked: list[str], failed_check: tuple[str, str] | None
    ) -> str:
        """*answer* with no requirement claimed done when its code was not run
        since it last changed, or its last check failed (DR-087)."""
        if unchecked:
            why = f"{', '.join(unchecked[:5])} changed after the last check"
        elif failed_check is not None:
            why = f"the last check failed (`{failed_check[0].splitlines()[0][:120]}`)"
        else:
            return answer
        if not _CLAIMED.search(answer):
            return answer
        return _UNPROVEN_NOTICE.format(why=why) + _CLAIMED.sub("[In Progress]", answer)

    @staticmethod
    def _note_unchecked(call: ToolCall, unchecked: list[str]) -> bool:
        """Add a changed code file to *unchecked*, and say whether it was one;
        prose needs no run (DR-087)."""
        path = posixpath.normpath(str(call.arguments.get("path") or ""))
        if posixpath.splitext(path)[1].lower() in _PROSE_SUFFIXES:
            return False
        if path not in unchecked:
            unchecked.append(path)
        return True

    def _similar_files_notice(
        self,
        call: ToolCall,
        result: ToolResult,
        before: str,
        opened: set[str],
        reminded: set[str],
    ) -> str:
        """What to add to the result of creating a file beside others of its
        kind when the stage opened none of them, else "" (DR-087).

        *before* is what the file held before the call (`_file_state`). Said
        once per folder and file type.
        """
        if (
            not self.requires_changes
            or before != "absent"
            or not result.executed
            or _is_error_result(result.content)
            or not setting("agent.similar_files_shown", _SIMILAR_FILES_SHOWN)
        ):
            return ""
        path = posixpath.normpath(str(call.arguments.get("path") or ""))
        folder, suffix = posixpath.dirname(path), posixpath.splitext(path)[1]
        if not suffix or suffix.lower() in _PROSE_SUFFIXES or f"{folder}*{suffix}" in reminded:
            return ""
        try:
            names = sorted(
                entry.name
                for entry in self._workspace.resolve(folder or ".").iterdir()
                if entry.suffix == suffix
                and entry.name != posixpath.basename(path)
                and entry.is_file()
            )
        except Exception:  # noqa: BLE001 - a reminder must never fail a write
            return ""
        if len(names) < 2 or any(posixpath.join(folder, name) in opened for name in names):
            return ""
        reminded.add(f"{folder}*{suffix}")
        shown = names[: setting("agent.similar_files_shown", _SIMILAR_FILES_SHOWN)]
        return _SIMILAR_FILES_NOTICE.format(
            count=len(names), suffix=suffix, names=", ".join(shown), path=path
        )

    def _file_state(self, call: ToolCall) -> str:
        """What a write call's target file holds now, as a digest.

        `absent` for a file that does not exist, and `unreadable` when the path
        cannot be read as a file (outside the workspace, a directory, a named
        pipe, which would block the read). A file past the journal's snapshot
        cap is not read: its size and modification time stand in for its
        content. Only the target file is looked at, not the folders above it.
        """
        path = call.arguments.get("path")
        if not isinstance(path, str):
            return "unreadable"
        try:
            target = self._workspace.resolve(path)
            if not target.exists():
                return "absent"
            if not target.is_file():
                return "unreadable"
            stat = target.stat()
            if stat.st_size > DEFAULT_MAX_SNAPSHOT_BYTES:
                return f"large:{stat.st_size}:{stat.st_mtime_ns}"
            return hashlib.sha256(target.read_bytes()).hexdigest()
        except Exception:  # noqa: BLE001 - unreadable means "cannot tell"
            return "unreadable"

    @staticmethod
    def _shape_digest(data: bytes) -> str:
        """Digest content with every run of digits collapsed.

        A copy of a check script often differs from its original only in a
        number — its own name written inside it, a counter. Those copies are
        still the same check.
        """
        return hashlib.sha256(_DIGIT_RUN.sub(b"#", data)).hexdigest()

    def _is_revert(
        self,
        call: ToolCall,
        versions: dict[str, set[str]],
        written: dict[str, str],
        copies: dict[str, str],
    ) -> bool:
        """Record the written file's content; True if it was written before.

        Before means this file had it, or — for content long enough not to be
        a coincidence, such as an empty ``__init__.py`` — any file did.
        """
        path = call.arguments.get("path")
        if not isinstance(path, str):
            return False
        try:
            data = self._workspace.resolve(path).read_bytes()
        except Exception:  # noqa: BLE001 - unreadable means "cannot tell"
            return False
        digest = hashlib.sha256(data).hexdigest()
        seen = versions.setdefault(_normalise_path(path), set())
        if digest in seen:
            return True
        seen.add(digest)
        if len(data) < _MIN_COPIED_CONTENT_BYTES:
            return False
        shape = self._shape_digest(data)
        original = written.get(shape)
        if original is not None:
            if original != _normalise_path(path):
                copies[posixpath.basename(path)] = posixpath.basename(original)
            return True
        written[shape] = _normalise_path(path)
        return False

    @staticmethod
    def _adds_read_coverage(
        content: str, coverage: dict[str, list[tuple[int, int]]]
    ) -> bool:
        """Record a read_file result's line range; False if all of it was seen.

        Results without the range header (errors, unknown formats) count as
        new, so this never hides anything the other guards would let through.
        """
        match = _READ_RANGE_HEADER.match(content)
        if match is None:
            return True
        path = match.group(1)
        start, end = int(match.group(2)), int(match.group(3))
        ranges = coverage.setdefault(path, [])
        if any(low <= start and end <= high for low, high in ranges):
            return False
        # Merge so that adjacent slices of one file cover what they span.
        merged: list[tuple[int, int]] = []
        for low, high in sorted([*ranges, (start, end)]):
            if merged and low <= merged[-1][1] + 1:
                merged[-1] = (merged[-1][0], max(merged[-1][1], high))
            else:
                merged.append((low, high))
        ranges[:] = merged
        return True

    def _is_new_evidence(
        self,
        call: ToolCall,
        content: str,
        seen: set[str],
        copies: dict[str, str] | None = None,
    ) -> bool:
        """Whether this result told the model something it did not already have.

        Digested rather than stored whole: a run may read a great many large
        files, and this set lives for the whole call.
        """
        # Longest first, so a name that contains another is replaced whole.
        for copy in sorted(copies or (), key=len, reverse=True):
            content = content.replace(copy, (copies or {})[copy])
        # Test runners print how long they took; a rerun that differs only
        # there taught nothing new.
        content = _ELAPSED_TIME.sub("<time>", content)
        if _is_error_result(content):
            # An error that differs only in a number teaches nothing new: a
            # model asking for process p473, then p474, ... gets a
            # fresh-looking error every round, and without this the
            # no-progress guard never trips (DR-084).
            content = _ANY_NUMBER.sub("<n>", content)
        digest = hashlib.sha256(
            f"{call.name}\x00{content}".encode(errors="replace")
        ).hexdigest()
        if digest in seen:
            return False
        seen.add(digest)
        return True

    @staticmethod
    def _final_stop_reason(completion: CompletionResult, memory: AgentMemory) -> str:
        """Classify a turn that made no tool call.

        A reasoning model that spends its whole output budget thinking returns
        empty content and no tool call. That is not an answer, and DR-009
        forbids presenting it as one — so it gets its own stop reason rather
        than being reported as a successful blank response.
        """
        if completion.is_empty:
            # Distinguish "ran out of room to answer" from "chose to say
            # nothing": they call for different advice to the user. Running out
            # of room is reported even after a draft: the draft was not the
            # answer the model was trying to write (DR-019, #20).
            if completion.finish_reason == "length":
                return "output_budget_exhausted"
            if not memory.last_content:
                return "empty_answer"
        return "answered"

    def _stream_round(
        self, messages: list[dict]
    ) -> Generator[str, None, CompletionResult]:
        """Forward content deltas, returning the assembled completion.

        Reasoning deltas are consumed here and re-emitted as events rather
        than yielded, so an Adapter iterating this stream receives the answer
        and only the answer.

        Checks the cancel token between chunks rather than only between
        rounds: a round can be the model generating for minutes, and a stop
        that had to wait for that to finish is the opposite of a stop
        (DR-030). The underlying stream is closed explicitly rather than left
        for garbage collection, so the connection — and the runtime still
        generating on the other end of it — is actually released now.
        """
        completion: CompletionResult | None = None
        chunks = self._model.stream(
            messages,
            tools=self._tools_schema,
            max_output_tokens=self._budget.max_output_tokens,
        )
        try:
            for chunk in chunks:
                if self._cancel.requested:
                    raise _RoundCancelled()
                if chunk.result is not None:
                    completion = chunk.result
                    continue
                if chunk.resent:
                    # DR-014 (amended, #22): the stream dropped after text was
                    # shown, and the round is being sent again. Said before the
                    # re-sent answer's text, so an Adapter can mark what is
                    # above as cut off and the text below as the answer.
                    self._emit("stream_resent", _STREAM_RESENT_NOTICE, stage=self.name)
                    continue
                if chunk.reasoning:
                    self._emit(
                        "agent_reasoning_delta", chunk.reasoning, stage=self.name
                    )
                if chunk.content:
                    yield chunk.content
        finally:
            # `ChatModel.stream` is declared as `Iterator`, not `Generator`
            # (DR-006 — a provider need not implement one to satisfy the
            # other), so a `close()` is a courtesy some, not all, provide.
            close = getattr(chunks, "close", None)
            if close is not None:
                close()
        if completion is None:
            # A provider that ended the stream without a terminal chunk still
            # has to produce *something* the loop can act on.
            completion = CompletionResult()
        return completion

    def repair_output(self, prompt: str, previous: str, complaint: str) -> CompletionResult:
        """Ask once, with no tools, for *previous* rewritten to satisfy *complaint*.

        For an output whose content is right but whose form is not, such as a
        missing required section. Re-running the stage for that discarded all
        the work behind the output and often repeated it for many minutes.
        """
        messages = [
            {"role": "system", "content": self.system_prompt()},
            {"role": "user", "content": self._with_stage_rules(prompt)},
            {"role": "assistant", "content": previous},
            {
                "role": "user",
                "content": (
                    f"{complaint}\n\nRewrite your response above in full with this "
                    "fixed. Keep its findings; do not investigate further."
                ),
            },
        ]
        prepared = self._budget.prepare(messages, None)
        return self._model.complete(
            prepared.messages,
            tools=None,
            max_output_tokens=self._budget.max_output_tokens,
        )

    def _answer_without_tools(
        self, memory: AgentMemory, usage: Usage, *, cause: str = "stalled"
    ) -> tuple[CompletionResult | None, Usage, bool]:
        """One round with no tools offered, for a model that keeps calling them.

        *cause* is what the nudge says it follows: ``stalled``, or
        ``context_thrashing`` when the window was too small to keep progress.

        Returns the completion when it carries an answer, else ``None``; and
        whether the reply was silent because it hit the output cap.
        """
        from ..errors import ContextBudgetError

        memory.add_user(self.forced_answer_notice)
        try:
            prepared = self._budget.prepare(
                memory.messages, None, request_index=memory.request_index
            )
            # Before the request, so the wait it starts is explained while it
            # lasts; a nudge after a stall, with no attempt to count (#79).
            self._emit(
                "agent_nudged",
                "asked for the final answer with tools disabled",
                stage=self.name,
                cause=cause,
            )
            completion = self._model.complete(
                prepared.messages,
                tools=None,
                max_output_tokens=self._budget.max_output_tokens,
            )
        except ContextBudgetError:
            return None, usage, False
        usage = _add_usage(usage, completion.usage)
        if completion.has_tool_calls or not completion.content.strip():
            out_of_room = completion.is_empty and completion.finish_reason == "length"
            return None, usage, out_of_room
        memory.add_assistant(completion.to_message())
        return completion, usage, False

    def _recover_text_tool_call(self, completion: CompletionResult) -> CompletionResult:
        """Rescue a tool call the model wrote as prose instead of structured output."""
        if completion.has_tool_calls or not completion.content:
            return completion
        recovered = parse_text_tool_call(completion.content, self._tools)
        if recovered is None:
            return completion
        return CompletionResult(
            content="",
            tool_calls=(recovered,),
            usage=completion.usage,
            finish_reason=completion.finish_reason,
        )

    def _emit(self, event_type: str, message: str = "", **data: Any) -> None:
        self._events.emit(Event(type=event_type, message=message, data=data))


def _normalise_path(value: str) -> str:
    """Collapse the interchangeable spellings of one workspace path.

    Only differences that cannot change which file is meant are collapsed:
    surrounding whitespace, backslash separators, a redundant `./`, and a
    trailing slash. The empty string and `"."` both name the root.
    """
    text = value.strip().replace("\\", "/")
    if not text:
        return "."
    return posixpath.normpath(text) or "."


def _looks_truncated(metrics: ContextMetrics | None, usage: Usage) -> bool:
    """Whether the provider's own token count says the request was cut down.

    Only a provider that reports usage can be checked, and only a round that
    actually sent something is meaningful — hence both guards before the
    ratio. Returning False on missing data is deliberate: an unknown is not
    evidence of truncation (DR-022).
    """
    if metrics is None or usage.prompt_tokens <= 0:
        return False
    estimated = metrics.estimated_input_tokens
    if estimated <= 0:
        return False
    return usage.prompt_tokens < estimated * setting(
        "agent.truncation_warning_ratio", TRUNCATION_WARNING_RATIO
    )


def _add_usage(total: Usage, addition: Usage) -> Usage:
    return Usage(
        prompt_tokens=total.prompt_tokens + addition.prompt_tokens,
        completion_tokens=total.completion_tokens + addition.completion_tokens,
    )
