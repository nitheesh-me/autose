"""The multi-stage runner behind `craft` and `forge` (DR-003, DR-005, DR-009).

`craft` is Plan → Execute → Validate. The runner takes its stage list as a
parameter rather than hard-coding it, so a tier with a different shape is a
different list given to the same runner, not a second pipeline that will drift.

Three rules the runner owns, which no stage is trusted to self-enforce:

* **The ledger is the contract** (DR-005). Every stage that touches
  requirements is re-parsed by the runner, must echo back exactly the IDs it
  was given, and a claimed pass with anything unverified is overridden into a
  loopback naming the specific unmet IDs.
* **The loop is bounded when a repo asks for it** (DR-009, amended by
  DR-030). A wall-clock budget and a loopback cap, both checked here, both
  raised as typed failures, and both unlimited by default — the runner's job
  is to enforce whatever bound it was given and to hold the stop signal the
  user can pull, not to guess a number that suits every model.
* **A malformed stage output is a stage failure**, retried with the parser's
  own complaint as feedback rather than failed outright. A small local model
  gets a format wrong sometimes, and handing it the exact error is far cheaper
  than failing the request — so by default it is retried for as long as the
  model's failures keep changing reason, or the user lets it (DR-030). An attempt
  that fails for the same reason `SAME_FAILURE_LIMIT` times in a row ends the
  stage, and every retry after the first waits a moment first (#130).
  A configured `max_format_retries` turns it back into a bounded loop that
  gives up after that many retries, whatever the reasons.
"""

from __future__ import annotations

import os
import re
import shutil
import time
from collections.abc import Callable, Generator, Sequence
from dataclasses import dataclass, replace

from ..common.agent import AgentResult
from ..common.cancel import CancelToken
from ..common.changes import ChangeJournal, track_changes
from ..common.context import ContextBudget
from ..common.events import Event, EventSink
from ..common.memory import ArtifactTooLargeError, RequestMemory
from ..common.tool_output import BoundedToolOutput, FileToolOutputStore
from ..common.tools.filesystem import read_inside
from ..common.workspace import Workspace
from ..errors import (
    ContextBudgetError,
    IterationBudgetExhausted,
    RunCancelled,
    StageExecutionError,
    TimeBudgetExhausted,
)
from ..limits import (
    UNLIMITED,
    count_limit,
    counted,
    describe_limit,
    duration_limit,
)
from ..prompt_overrides import resolve_prompt
from ..requirements import (
    REQUIREMENT_TEXT_FIXED,
    Requirement,
    RequirementsFormatError,
    as_payload,
    format_requirements,
    keep_planned_text,
    parse_requirements,
    require_same_ids,
    strip_requirements_section,
    summarise,
)
from ..settings import setting
from ..tuning import Tuning
from .base import WorkflowOutcome, WorkflowRequest
from .named_files import named_files_section
from .review import PlanDecision, PlanReview
from .run_changes import commands_section, run_changes
from .stages import (
    DESIGN,
    EXECUTE,
    PLAN,
    STAGES,
    VALIDATE,
    VALIDATE_SCRATCH_DIRECTORY,
    StageAgent,
    StageSpec,
    scratch_is_link,
)
from .verdict import Verdict, derive_verdict

__all__ = ["StagedWorkflow", "WorkflowBounds", "DEFAULT_BOUNDS"]

#: How many attempts in a row a stage with no configured `max_format_retries`
#: may fail for the same reason before it fails for good (DR-030, #130). An
#: attempt fails when `_adopt` refuses its reply, or when it ends incomplete
#: (an empty turn, a reply cut off), except when a configured `max_tool_rounds`
#: cut it off, which is not counted. A model whose failures change reason is still
#: retried until it succeeds or is stopped; one that gets the same complaint
#: this many times is not going to answer differently on the next try, and
#: retrying it only spends requests.
SAME_FAILURE_LIMIT = 5

#: Seconds to wait before each retry of a stage after its first retry (DR-030,
#: #130). The first retry is not delayed, so a model that fixes its output when
#: shown the complaint once loses nothing; after that, a model answering at
#: once gets about one attempt a second rather than thousands. A stop ends the
#: wait (`_wait`).
RETRY_PAUSE_SECONDS = 1.0

#: A missing-section complaint, once `_failure_reason` has folded it.
_MISSING_SECTION = re.compile(r"\Amissing the '(?P<section>[^']+)' section\b")
#: Complaints, folded, whose rest is the model's output (the line, the IDs):
#: each kind is one reason, whatever follows (#161).
_FOLDED_KINDS = (
    ("malformed ledger line:", "malformed:"),
    ("duplicate requirement id:", "duplicate:"),
    ("the requirement ids changed:", "ids-changed:"),
)
#: An artifact over the size limit, folded: its length is the model's; which
#: artifact it is, is not.
_TOO_LARGE = re.compile(r"\Athe '(?P<name>[^']+)' artifact is \d+ characters, over the ")
#: A refused-status complaint, folded. The quoted status is the model's; the
#: last "; this stage may only use:" starts the allowed list, whatever it quotes.
_REFUSED_STATUS = re.compile(
    r"\Arequirement (?P<id>\S+) has status .*; this stage may only use: (?P<allowed>.*)\Z"
)


def _failure_reason(complaint: str) -> str:
    """What two failed attempts must share to count as the same failure (#130).

    The complaint with runs of whitespace folded to one space and case folded,
    so a difference in spacing or case alone is not progress. For a missing
    section, only the section's name counts, whatever the rest of the message
    says. What varies with the model's output does not count either (#161):
    a malformed ledger line, a duplicate requirement ID and changed requirement
    IDs are one reason each, whatever they quote; an artifact over the size
    limit counts by which artifact, not by its length; and a refused status
    counts by its requirement and the statuses allowed, whatever status it
    quotes. Anything else that differs makes it a different reason. The kinds
    are prefixed so that no complaint's text can equal another kind's reason.
    """
    text = " ".join(complaint.split()).casefold()
    missing = _MISSING_SECTION.match(text)
    if missing:
        return f"missing:{missing.group('section')}"
    for prefix, reason in _FOLDED_KINDS:
        if text.startswith(prefix):
            return reason
    too_large = _TOO_LARGE.match(text)
    if too_large:
        return f"too-large:{too_large.group('name')}"
    status = _REFUSED_STATUS.match(text)
    if status:
        return f"status:{status.group('id')} {status.group('allowed')}"
    return f"text:{text}"


def _retry_pause(attempt: int) -> float:
    """Seconds to wait before attempt ``attempt + 1``, after attempt ``attempt`` failed.

    Every attempt but the last of a stage ends in a retry, so attempt 1 is
    followed by the first retry, which does not wait, and every later one is.
    """
    return (
        setting("workflow.retry_pause_seconds", RETRY_PAUSE_SECONDS)
        if attempt >= 2
        else 0.0
    )


#: How often `_wait` looks at the cancel token while it waits.
_WAIT_SLICE_SECONDS = 0.05


def _wait(cancel: CancelToken, seconds: float) -> None:
    """Wait *seconds*, or until a stop is asked for, whichever comes first.

    In short sleeps that read `cancel.requested`, not `CancelToken.wait`: in
    the terminal the run and the ctrl-c handler share the main thread, and a
    handler that calls `Event.set()` while this thread is inside
    `Event.wait()` holding the event's lock would block on that lock.
    """
    deadline = time.monotonic() + seconds
    while not cancel.requested:
        left = deadline - time.monotonic()
        if left <= 0:
            return
        time.sleep(min(_WAIT_SLICE_SECONDS, left))


@dataclass(frozen=True)
class WorkflowBounds:
    """The two independent bounds DR-009 requires, plus stage-retry limits.

    Both bounds are needed when either is used, not one: runtime varies
    enormously by model and hardware, so a time budget alone cannot express how
    many failed recovery attempts are reasonable — and an iteration cap alone
    cannot stop a single stage from running for an hour on slow hardware.

    Every field is ``-1`` — unlimited — by default (DR-030). The normalised
    properties below, not the raw fields, are what the runner branches on; the
    raw values stay as configured so an event or a message can report what a
    repo actually asked for.
    """

    #: How many times Validate may send work back (DR-009). The next rejection
    #: stops the workflow, so a cap of 3 permits three loopbacks and four
    #: attempts at passing (#8). Like every count, it is at least 1 (DR-030).
    max_validation_iterations: int = UNLIMITED
    #: Wall-clock ceiling for the whole request.
    time_budget_seconds: float = float(UNLIMITED)
    #: Re-attempts of one stage whose output failed to parse.
    max_format_retries: int = UNLIMITED
    #: Tool-calling rounds inside a single stage call.
    max_tool_rounds: int = UNLIMITED

    @property
    def validation_iterations(self) -> int | None:
        """The loopback cap as a count, or ``None`` for unlimited."""
        return count_limit(self.max_validation_iterations)

    @property
    def time_budget(self) -> float | None:
        """The wall-clock budget in seconds, or ``None`` for unlimited."""
        return duration_limit(self.time_budget_seconds)

    @property
    def stage_attempts(self) -> int | None:
        """Total attempts allowed at one stage — retries *plus* the first try.

        ``None`` for unlimited. Doing the ``+ 1`` here rather than at the call
        site is what keeps "2 retries" from being read as "2 attempts" by one
        reader and "3" by another.
        """
        retries = count_limit(self.max_format_retries, minimum=0)
        return None if retries is None else retries + 1

    @property
    def unlimited(self) -> bool:
        """Whether nothing here bounds the run but the user (DR-030)."""
        return (
            self.validation_iterations is None
            and self.time_budget is None
            and self.stage_attempts is None
            and count_limit(self.max_tool_rounds) is None
        )


DEFAULT_BOUNDS = WorkflowBounds()


def _bounds_from_tuning(tier: str, tuning: Tuning) -> WorkflowBounds:
    """A repo's configured tuning for *tier*, in `WorkflowBounds` shape (DR-021).

    Each tier in `TIERS` has its own `Tuning` section (`tier` names it), so a
    repo can bound one tier without bounding another. A default `Tuning()`
    leaves every field unlimited (DR-030).
    """
    bounds = tuning.bounds(tier)
    return WorkflowBounds(
        max_validation_iterations=bounds.max_validation_iterations,
        time_budget_seconds=bounds.time_budget_seconds,
        max_format_retries=bounds.max_format_retries,
        max_tool_rounds=bounds.max_tool_rounds,
    )


class _Clock:
    """The wall-clock budget, isolated so tests can drive it deterministically.

    A budget of ``None`` — the default now (DR-030) — still times the run, and
    still reports how long it took; it simply never declares itself exhausted.
    """

    def __init__(
        self, budget_seconds: float | None, now: Callable[[], float] | None = None
    ) -> None:
        self._now = now or time.monotonic
        self._budget = duration_limit(budget_seconds)
        self._started = self._now()

    @property
    def elapsed(self) -> float:
        return self._now() - self._started

    @property
    def remaining(self) -> float | None:
        """Seconds left, or ``None`` when the run is untimed."""
        if self._budget is None:
            return None
        return max(0.0, self._budget - self.elapsed)

    @property
    def exhausted(self) -> bool:
        return self._budget is not None and self.elapsed >= self._budget


#: The reason a stage stopped by the time budget gives (DR-009, #4).
TIME_BUDGET_REASON = "the time budget ran out"


class _StageStop(CancelToken):
    """A stage's stop signal: the person's (*parent*), or the time budget.

    The stage's agent checks it where it checks a person's stop: before each
    round, between tool calls, and while a reply streams (DR-030). Once the
    budget has run out it reads as requested, with :data:`TIME_BUDGET_REASON`
    and the cause ``"time_budget"``, so the stage stops as a person's stop
    stops it (DR-009, #4): a streaming reply is abandoned when its next piece
    arrives, while a model request already sent without streaming, and a
    running tool call or command, finish first.

    Whose stop it is is decided once, the first time it reads as requested,
    so the agent's event and the runner's outcome agree: the person's when
    they had asked by then (theirs wins), else the budget's.
    """

    __slots__ = ("_parent", "_expired", "_fired")

    def __init__(self, parent: CancelToken, expired: Callable[[], bool]) -> None:
        super().__init__()
        self._parent = parent
        self._expired = expired
        self._fired = ""

    def request(self, reason: str = "") -> bool:
        return self._parent.request(reason)

    def clear(self) -> None:
        self._parent.clear()

    @property
    def requested(self) -> bool:
        if self._fired:
            return True
        if self._parent.requested:
            self._fired = "person"
        elif self._expired():
            self._fired = "time_budget"
        return bool(self._fired)

    @property
    def reason(self) -> str:
        if not self.requested:
            return ""
        return TIME_BUDGET_REASON if self._fired == "time_budget" else self._parent.reason

    @property
    def cause(self) -> str:
        return "time_budget" if self.requested and self._fired == "time_budget" else ""

    def wait(self, timeout: float | None = None) -> bool:
        """Wait on the person's stop only; the budget is read, not waited on.
        Nothing waits on a stage's stop today."""
        return self._parent.wait(timeout)

    def __bool__(self) -> bool:
        return self.requested


#: A request that says, in so many words, to leave the files alone (DR-085).
#: It is read as words, one pass over the text (the person writes it, so it
#: can be long), and a phrase counts only when it is the whole request: it
#: must end its clause. "Don't change the code style" asks for a change that
#: keeps the style, "don't edit anything in harness/" names a place, and a bug
#: report about "saving a document with no changes" asks for a fix; none of
#: them is a wish for no changes, and none matches. A word is letters and
#: digits, with ' or - inside it; any other character but a space is a word of
#: its own; a line break (with any blank lines after it) is the word "\n".
_WORDS = re.compile(r"\w+(?:['-]\w+)*|\n\s*|\S")
_NEGATIONS = ("don't", "dont", "never", "without")  # and "do not"
_CHANGE_VERBS = ("chang", "modif", "edit", "touch", "alter", "writ")  # stems
_MAKE_VERBS = ("make", "makes", "making", "do", "doing")
_DETERMINERS = ("any", "the", "my", "a")
_OBJECTS = ("file", "files", "code", "anything", "repo", "repository", "codebase", "project")
_CHANGE_NOUNS = ("change", "changes", "edit", "edits", "modification", "modifications")
#: "file changes", "code changes".
_KINDS = ("file", "code")
#: What may follow a whole request: the end of the text, any character that
#: is not a letter or digit (". , ! * ` \" … 🙏"), except "/" and "'" which
#: join a path or a quote to it; or a word that starts the next clause or says
#: when ("don't change any files and just explain", "... at all", "... until I
#: approve", "... for now").
_NOT_ENDS = ("/", "'")
_GOES_ON = ("and", "or", "so", "then", "just", "only", "please", "thanks", "thank", "at",
            "whatsoever", "yet", "now", "either", "i", "we", "you", "until", "till", "unless",
            "before", "again", "whatever", "here", "right", "this", "as", "because", "since",
            "while", "i'm", "i'd", "i'll", "we're", "we'd", "we'll")
#: Words that end a request only when its clause ends right after them: "don't
#: modify the code directly." but not "never make changes directly on main".
_THEN_END = ("directly", "yourself", "today")
#: "No changes needed", "no changes should be made", "no changes are
#: required": after "changes", these say the request is the whole of it.
_MADE = ("made", "needed", "required", "necessary", "wanted")
_MODALS = ("should", "must", "will", "shall", "can", "may", "to")  # "... to be made"
#: A line break ends the clause too, unless the next line goes on with a place
#: ("don't edit anything" / "in harness/"), as a wrapped line does.
_NARROWERS = ("in", "under", "inside", "within", "except", "other", "but", "outside")
#: What may come before "no changes" when it is a request ("make no changes",
#: "just explain, no changes"), unlike "with no changes" or "there are no changes".
_LEADS_IN = ("make", "please", "want", "like", "but", "and", "just", "so", "sure", "ensure",
             "absolutely", "strictly")


def _skip(words: list[str], i: int) -> int:
    """Past a line break inside a phrase: a wrapped line does not end it."""
    return i + 1 if i < len(words) and words[i] == "\n" else i


def _is_word(word: str) -> bool:
    return word[0].isalnum() or word[0] == "_"


def _is_mark(word: str) -> bool:
    """A mark that ends a clause, and after which a request can start."""
    return not _is_word(word) and word not in _NOT_ENDS


def _plain_ends(words: list[str], i: int) -> bool:
    if i == len(words):
        return True
    word = words[i]
    if word == "\n":
        return i + 1 == len(words) or words[i + 1] not in _NARROWERS
    return (_is_mark(word) or word in _GOES_ON
            or (word == "for" and words[i + 1:i + 2] == ["now"]))


def _ends(words: list[str], i: int) -> bool:
    return _plain_ends(words, i) or (
        i < len(words) and words[i] in _THEN_END and _plain_ends(words, i + 1))


def _object_ends(words: list[str], i: int) -> bool:
    """`[any|the|my|a] (file|files|code|anything)` at *i*, ending its clause."""
    i = _skip(words, i)
    if i < len(words) and words[i] in _DETERMINERS:
        i = _skip(words, i + 1)
    if i < len(words) and words[i] == "source":
        i = _skip(words, i + 1)  # "the source code", "the source files"
    return i < len(words) and words[i] in _OBJECTS and _ends(words, i + 1)


def _after_made(words: list[str], j: int) -> int:
    """Past "(should|must|...|to) be made", "(are|is) needed" or "made" at *j*,
    or *j* itself."""
    w = words[j:j + 3]
    if len(w) == 3 and w[0] in _MODALS and w[1] == "be" and w[2] in _MADE:
        return j + 3
    if len(w) >= 2 and w[0] in ("are", "is") and w[1] in _MADE:
        return j + 2
    if w and w[0] in _MADE:
        return j + 1
    return j


def _changes_end(words: list[str], i: int) -> bool:
    """After "changes" and any "should be made" or "needed": the clause ends, or
    goes on "to the code" and then ends."""
    j = _skip(words, i)
    k = _after_made(words, j)
    if k != j:
        i, j = k, _skip(words, k)
    if j < len(words) and words[j] == "to" and _object_ends(words, j + 1):
        return True
    return _ends(words, i)


def _is_change_verb(word: str) -> bool:
    return any(
        word.startswith(stem) and all(c.isalnum() or c == "_" for c in word[len(stem):])
        for stem in _CHANGE_VERBS
    )


def _asks_at(words: list[str], i: int) -> bool:
    """Whether a whole request for no changes starts at word *i*. Reads a bounded
    number of words from *i*, so the scan over all of them is linear."""
    j: int | None = None
    if words[i] == "do":
        k = _skip(words, i + 1)
        if k < len(words) and words[k] == "not":
            j = _skip(words, k + 1)
    elif words[i] in _NEGATIONS:
        j = _skip(words, i + 1)
    if j is not None and j < len(words):
        if _is_change_verb(words[j]) and _object_ends(words, j + 1):
            return True  # "do not change any files"
        if words[j] in _MAKE_VERBS:
            k = _skip(words, j + 1)
            if k < len(words) and words[k] in _DETERMINERS:
                k = _skip(words, k + 1)
            if k < len(words) and words[k] in _KINDS:
                k = _skip(words, k + 1)  # "any code changes"
            if k < len(words) and words[k] in _CHANGE_NOUNS and _changes_end(words, k + 1):
                return True  # "do not make any changes"
    if words[i] == "no" and (i == 0 or _is_mark(words[i - 1]) or words[i - 1] in _LEADS_IN):
        k = _skip(words, i + 1)
        if k < len(words) and words[k] in _KINDS:
            k = _skip(words, k + 1)
        return k < len(words) and words[k] == "changes" and _changes_end(words, k + 1)
    return False


def _words(prompt: str) -> list[str]:
    found = _WORDS.findall(prompt.lower().replace("\u2019", "'"))
    return ["\n" if w[0] == "\n" else w for w in found]


def asks_for_no_changes(prompt: str) -> bool:
    """Whether *prompt* asks for no file changes at all."""
    words = _words(prompt or "")
    return any(_asks_at(words, i) for i in range(len(words)))


class StagedWorkflow:
    """Runs an ordered list of stages with bounded validation loopback."""

    def __init__(
        self,
        tier: str,
        stages: Sequence[str],
        *,
        bounds: WorkflowBounds | None = None,
        clock: Callable[[], float] | None = None,
        pause: Callable[[CancelToken, float], object] | None = None,
    ) -> None:
        self._tier = tier
        self._stages = tuple(stages)
        # None means "derive from the request's configured tuning" (DR-021);
        # an explicit value here — as tests pass — always wins over that.
        self._explicit_bounds = bounds
        self._clock_source = clock
        # How the wait between format retries is spent: `_wait` by default,
        # which a stop cuts short; a test passes its own to stay off the clock.
        self._pause = pause or _wait

    def _bounds_for(self, request: WorkflowRequest) -> WorkflowBounds:
        return self._explicit_bounds or _bounds_from_tuning(self._tier, request.tuning)

    @property
    def tier(self) -> str:
        return self._tier

    @property
    def stages(self) -> tuple[str, ...]:
        return self._stages

    # -- entry points ------------------------------------------------------

    def run(self, request: WorkflowRequest) -> WorkflowOutcome:
        stream = self.stream(request)
        try:
            while True:
                next(stream)
        except StopIteration as stop:
            outcome: WorkflowOutcome = stop.value
            return outcome

    def stream(
        self, request: WorkflowRequest
    ) -> Generator[str, None, WorkflowOutcome]:
        """Run every stage, yielding the final answer text at the end.

        Only the final answer is *yielded*. A stage's own prose is streamed as
        `stage_output_delta` events instead, because a plan and an execution
        summary are distinct artifacts an Adapter renders in their own right —
        concatenating four stages' output into one answer would be nonsense to
        read, and would make the answer unusable as session history (DR-004).
        """
        memory = RequestMemory(request.prompt)
        bounds = self._bounds_for(request)
        clock = _Clock(bounds.time_budget, self._clock_source)
        loopbacks = 0
        index = 0
        feedback = ""
        # Whether the last loopback re-ran validation. Only one in a row: a
        # validator that twice cannot check something hands it to execute.
        rechecked = False
        # The reason the pass before a re-check failed the work with. Nothing
        # has confirmed or ruled it out until the re-check checks (#159).
        unconfirmed = ""
        # The requirements that pass left unmet, to tell which of them the
        # re-check has since verified.
        unconfirmed_ids: tuple[str, ...] = ()
        # Check scripts earlier validation passes wrote, kept across rounds.
        # The scratch directory is emptied after every pass, so without this a
        # later pass never re-runs them — and a fix for one finding broke what
        # an earlier pass had confirmed (a second \multicolumn in a row stopped
        # parsing) with no pass noticing.
        earlier_checks: dict[str, str] = {}
        plan_passes = 0
        # Execute has run in this run: a re-plan comes after it, and files may
        # have changed, through a shell command too, which is not tracked (#37).
        executed = False
        emit = _Emitter(request.events, self._tier)

        emit.workflow_started(self._stages, bounds)
        last_stage = ""
        try:
            while index < len(self._stages):
                self._check_time(clock, bounds, self._stages[index], loopbacks, memory, request)
                self._check_cancelled(request, self._stages[index], memory)
                stage = STAGES[self._stages[index]]
                last_stage = stage.name

                emit.stage_started(stage, iteration=loopbacks + 1)
                if stage.name == VALIDATE and _restore_checks(
                    request.workspace, earlier_checks
                ):
                    # A re-check follows the pass that wrote them, with no
                    # stage in between to change the work (#160).
                    notice = RECHECK_CHECKS_NOTICE if rechecked else EARLIER_CHECKS_NOTICE
                    feedback = "\n\n".join(part for part in (feedback, notice) if part)
                try:
                    result = self._run_stage(
                        stage, request, memory, feedback, emit, clock, bounds
                    )
                finally:
                    if stage.name == VALIDATE:
                        _keep_checks(request.workspace, earlier_checks)
                        _remove_scratch(request.workspace)
                feedback = ""
                executed = executed or stage.name == EXECUTE
                # DR-009: a stage that ran past the budget ends the run here,
                # before its result is acted on. Checked only at the top of
                # the next stage, the last one (or a passing Validate) had no
                # check after it and was reported completed (#4).
                self._check_time(clock, bounds, stage.name, loopbacks, memory, request)

                if stage.name == PLAN and request.plan_review is not None:
                    plan_passes += 1
                    revision = self._review_plan(
                        stage, request, memory, emit, plan_passes, executed
                    )
                    if revision:
                        # Sent back by the reviewer: Plan again, with what they
                        # asked for (DR-045). The person asked for a different
                        # plan, so its ledger may differ too; the old one is
                        # not a contract to keep. After a loopback Execute has
                        # already written, and the new plan has to know (#37).
                        memory.requirements = ()
                        feedback = _revision_feedback(revision, memory, executed)
                        continue

                if stage.name == VALIDATE:
                    verdict = self._judge(result.content, memory)
                    cap = bounds.validation_iterations
                    # A rejection past the cap sends nothing back: the run
                    # ends on it, and the verdict says so (#191).
                    ends_run = not verdict.passed and cap is not None and loopbacks + 1 > cap
                    emit.verdict(verdict, memory, ends_run=ends_run)
                    if verdict.passed:
                        # One approving pass ends the run (DR-068).
                        break
                    loopbacks += 1
                    # What this pass is recorded as, before anything is added.
                    attempt = verdict.feedback
                    if rechecked and verdict.unchecked_only:
                        # The re-check checked nothing either: Execute, or the
                        # message when the cap ends the run here, is told the
                        # first pass's reason too, as unconfirmed (#159). Kept
                        # out of the attempt, as below.
                        verdict = _with_unconfirmed(verdict, unconfirmed, unconfirmed_ids)
                    if cap is not None and loopbacks > cap:
                        raise IterationBudgetExhausted(
                            f"Validation rejected the work {loopbacks} time(s), "
                            f"and the cap allows {cap} send-back(s). The task is NOT "
                            f"complete. Last feedback: {verdict.feedback}",
                            stage=VALIDATE,
                            iterations=loopbacks,
                        )
                    if verdict.unchecked_only and not rechecked:
                        # The validator ran out before checking what is unmet.
                        # Sending that to execute asks it to fix nothing (and
                        # EXECUTE_REQUIRES_CHANGES makes it change something
                        # anyway); a fresh validation pass is the fix, told
                        # what this one said (#7). What is recorded as an attempt
                        # is a fact, not the reason or the instruction: under "do
                        # not repeat these approaches" either would read as an
                        # instruction not to do it (#160).
                        attempt = _unchecked_attempt(verdict)
                        unconfirmed, unconfirmed_ids = verdict.reason, tuple(verdict.unmet)
                        verdict = _recheck(verdict)
                        rechecked = True
                    else:
                        rechecked = False
                        unconfirmed, unconfirmed_ids = "", ()
                    memory.record_attempt(verdict.target, attempt)
                    feedback = verdict.feedback
                    index = self._index_of(verdict.target)
                    emit.loopback(verdict, loopbacks, cap)
                    continue

                index += 1

            # The last stage (or a passing Validate) is not followed by the
            # check at the top of the loop. A stop asked for while it ran, in
            # a call that does not look at the cancel token (the forced
            # answer, a format repair, the end of a streamed reply), still
            # makes this a stopped run (DR-030).
            self._check_cancelled(request, last_stage, memory)
            answer = self._final_answer(memory)
            emit.workflow_finished("completed", clock.elapsed)
            yield answer
            return WorkflowOutcome(
                tier=self._tier,
                answer=answer,
                stop_reason="completed",
                usage=emit.usage,
                artifacts=memory.artifacts,
                files_changed=memory.files_changed,
                changes=_recorded_changes(request),
                requirements=as_payload(memory.requirements),
                route=tuple(emit.route),
            )
        except RunCancelled as exc:
            # DR-030: stopping on purpose is not a failure, and everything the
            # run had already produced is kept — the artifacts each finished
            # stage wrote, and the journal `/undo` reverts from (DR-024). It is
            # still not a completed task, so `succeeded` stays false.
            emit.workflow_finished("cancelled", clock.elapsed, detail=str(exc))
            yield str(exc)
            return WorkflowOutcome(
                tier=self._tier,
                answer=str(exc),
                stop_reason="cancelled",
                usage=emit.usage,
                artifacts=memory.artifacts,
                files_changed=memory.files_changed,
                changes=_recorded_changes(request),
                requirements=as_payload(memory.requirements),
                route=tuple(emit.route),
            )
        except (IterationBudgetExhausted, TimeBudgetExhausted) as exc:
            # DR-009: a bound being hit is its own outcome, never a success.
            emit.workflow_finished(_bound_reason(exc), clock.elapsed, detail=str(exc))
            yield str(exc)
            return WorkflowOutcome(
                tier=self._tier,
                answer=str(exc),
                stop_reason=_bound_reason(exc),
                usage=emit.usage,
                artifacts=memory.artifacts,
                files_changed=memory.files_changed,
                changes=_recorded_changes(request),
                requirements=as_payload(memory.requirements),
                route=tuple(emit.route),
            )
        except StageExecutionError as exc:
            emit.workflow_finished("stage_failed", clock.elapsed, detail=str(exc))
            yield str(exc)
            return WorkflowOutcome(
                tier=self._tier,
                answer=str(exc),
                stop_reason="stage_failed",
                usage=emit.usage,
                artifacts=memory.artifacts,
                files_changed=memory.files_changed,
                changes=_recorded_changes(request),
                requirements=as_payload(memory.requirements),
                route=tuple(emit.route),
            )

    # -- one stage ----------------------------------------------------------

    def _review_plan(
        self,
        stage: StageSpec,
        request: WorkflowRequest,
        memory: RequestMemory,
        emit: _Emitter,
        pass_number: int,
        executed: bool = False,
    ) -> str:
        """Put the plan to the reviewer (DR-045); return feedback to revise with.

        An edited plan is adopted through the same checks as the model's own,
        and a reviewer whose edit fails them is asked again with the reason.
        "Stop" ends the run as a stop does (DR-030): the work so far is kept.
        A re-plan Validate asked for comes after Execute (`executed`), so the
        review shows the files already changed, and a stop there ends as any
        other stop does, naming them; it never says nothing changed (#37).
        """
        gate = request.plan_review
        assert gate is not None
        problem = ""
        while True:
            plan = memory.artifacts.get(stage.artifact or PLAN, "")
            if memory.requirements:
                plan = f"{plan.rstrip()}\n\n{format_requirements(memory.requirements)}"
            review = PlanReview(
                plan=plan,
                requirements=as_payload(memory.requirements),
                pass_number=pass_number,
                problem=problem,
                files_changed=memory.files_changed,
                after_execute=executed,
            )
            emit.plan_review_requested(review)
            decision = gate.review(review)
            emit.plan_reviewed(decision, pass_number)
            if decision.action == "approve":
                return ""
            if decision.action == "revise":
                return decision.feedback.strip() or "revise the plan"
            if decision.action == "stop":
                reason = decision.feedback.strip() or "plan not accepted"
                raise RunCancelled(
                    # After a loopback Execute has already run: say what was
                    # kept and changed, as any other stop does (DR-030, #37).
                    _cancellation_message(
                        PLAN, memory, reason, request.review_words(), request.journal
                    )
                    + (
                        " Files a shell command changed are not listed; check the workspace."
                        if memory.files_changed
                        else " Execute has already run, so files may have changed; ones a "
                        "command changed are not listed. Check the workspace."
                    )
                    if executed or memory.files_changed
                    else (
                        "Stopped at plan review, before anything was changed. "
                        + (decision.feedback.strip() or "The plan was not accepted.")
                    ),
                    stage=PLAN,
                    reason=reason,
                )
            try:
                self._adopt(stage, decision.plan, memory, rescope=True)
            except (RequirementsFormatError, ArtifactTooLargeError) as exc:
                problem = str(exc)
                continue
            return ""

    def _run_stage(
        self,
        stage: StageSpec,
        request: WorkflowRequest,
        memory: RequestMemory,
        feedback: str,
        emit: _Emitter,
        clock: _Clock,
        bounds: WorkflowBounds,
    ) -> AgentResult:
        """Run one stage, re-attempting format failures until told to stop.

        "Until told to stop" is the default (DR-030): `stage_attempts` is
        ``None`` unless a repo configured `max_format_retries`, and the loop
        then ends when the stage produces a valid output, when the user asks
        the run to stop, or when `SAME_FAILURE_LIMIT` attempts in a row failed
        for the same reason (#130). Every retry after the first waits
        `RETRY_PAUSE_SECONDS` first, so a model that answers at once is not
        asked again at the endpoint's full speed. A configured
        `max_format_retries` is the only count that applies when it is set.
        """
        complaint = ""
        attempt = 0
        # The reason the last attempt failed for, and how many attempts in a
        # row failed for it: an incomplete attempt (an empty turn, a reply cut
        # off) and a refused one alike, each with its own complaint.
        last_reason = ""
        same_in_a_row = 0
        pause = 0.0

        def give_up_if_stuck(said: str, cause: Exception | None = None) -> None:
            """Fail the stage if this is the limit-th failure in a row for one reason.

            *said* is the reason as the message to the person puts it.
            """
            nonlocal last_reason, same_in_a_row
            reason = _failure_reason(complaint)
            same_in_a_row = same_in_a_row + 1 if reason == last_reason else 1
            last_reason = reason
            if bounds.stage_attempts is None and same_in_a_row >= setting(
                "workflow.same_failure_limit", SAME_FAILURE_LIMIT
            ):
                # DR-030 as amended for #130: with no cap configured, a model
                # that failed the same way this many times is stuck.
                if not said.endswith((".", "!", "?")):
                    said += "."
                raise StageExecutionError(
                    stage.name,
                    f"stopped after {same_in_a_row} attempts in a row failed for "
                    f"the same reason: {said} Another attempt is "
                    "unlikely to go differently with this model. To keep "
                    f"retrying, set tuning.{self._tier}.max_format_retries to "
                    "the number of retries to allow.",
                ) from cause

        for attempt in counted(bounds.stage_attempts):
            if pause:
                # Cut short by a stop, which the check below then reports.
                self._pause(request.cancel, pause)
                pause = 0.0
            self._check_time(clock, bounds, stage.name, attempt, memory, request)
            self._check_cancelled(request, stage.name, memory)
            # The stage stops where a person's stop is seen, also when the
            # time budget runs out (DR-009, #4).
            stop = _StageStop(request.cancel, lambda: clock.exhausted)
            agent = self._build_agent(stage, request, memory, bounds, stop)
            prompt = self._stage_prompt(stage, request, memory, feedback, complaint)

            try:
                result = self._call_stage(agent, stage, prompt, request, emit)
            except ContextBudgetError as exc:
                # DR-009: a context-budget failure is a typed stage failure,
                # never a silently degraded artifact.
                raise StageExecutionError(
                    stage.name, str(exc), recoverable=False
                ) from exc

            emit.add_usage(result.usage)
            if result.stop_reason == "cancelled" and stop.cause == "time_budget":
                # The time budget ran out in the middle of the stage: it
                # stopped as it does for a person, keeping nothing of the
                # stopped stage, and the run ends as the budget's end does
                # (DR-009, #4, Discussion #179).
                raise self._out_of_time(bounds, stage.name, attempt, memory, request)
            if result.stop_reason == "cancelled":
                # The agent stopped mid-round because the user asked it to.
                # Retrying would be answering a stop request with more work.
                raise RunCancelled(
                    _cancellation_message(
                        stage.name, memory, request.cancel.reason, request.review_words(),
                        request.journal,
                    ),
                    stage=stage.name,
                    reason=request.cancel.reason,
                )
            if not result.complete:
                complaint = (
                    "Your previous attempt stopped before finishing "
                    f"({result.stop_reason}). Produce the complete output this time."
                )
                # A stop asked for during a call that did not see it (the
                # forced answer) ends the run as stopped, not as a retry that
                # will not happen or a failed stage (DR-030); so does the time
                # budget running out during that call (#4).
                self._check_cancelled(request, stage.name, memory)
                self._check_time(clock, bounds, stage.name, attempt, memory, request)
                if result.stop_reason == "round_cap":
                    # A configured `max_tool_rounds` cut it off: it may still be
                    # making progress, so it is not counted as stuck (#130).
                    last_reason, same_in_a_row = "", 0
                else:
                    give_up_if_stuck(f"each stopped before finishing ({result.stop_reason}).")
                emit.stage_retry(stage, attempt, complaint)
                pause = _retry_pause(attempt)
                continue

            try:
                self._adopt(stage, result.content, memory)
            except (RequirementsFormatError, ArtifactTooLargeError) as exc:
                complaint = str(exc)
                repaired = (
                    self._repair_format(
                        agent, stage, prompt, result, complaint, memory, emit, stop
                    )
                    if isinstance(exc, RequirementsFormatError)
                    else None
                )
                if repaired is None and isinstance(exc, RequirementsFormatError):
                    repaired = self._keep_ledger(stage, result, complaint, memory, emit)
                if repaired is not None:
                    emit.stage_finished(stage, repaired, memory)
                    return repaired
                # A stop that skipped the repair ends the run as stopped, not
                # as a retry that will not happen or a failed stage (DR-030);
                # so does the time budget, which skips it too (#4).
                self._check_cancelled(request, stage.name, memory)
                self._check_time(clock, bounds, stage.name, attempt, memory, request)
                give_up_if_stuck(complaint.strip(), exc)
                emit.stage_retry(stage, attempt, complaint)
                pause = _retry_pause(attempt)
                continue

            emit.stage_finished(stage, result, memory)
            return result

        # Reachable only where a repo configured `max_format_retries`; with the
        # default the loop above ends by succeeding, by being stopped, or by
        # the same failure `SAME_FAILURE_LIMIT` times in a row.
        raise StageExecutionError(
            stage.name,
            f"could not produce a valid output after {attempt} attempt(s). "
            f"Last problem: {complaint}",
        )

    def _repair_format(
        self,
        agent: StageAgent,
        stage: StageSpec,
        prompt: str,
        result: AgentResult,
        complaint: str,
        memory: RequestMemory,
        emit: _Emitter,
        cancel: CancelToken,
    ) -> AgentResult | None:
        """Fix a malformed but otherwise finished output in place, if possible.

        A missing ledger section used to re-run the whole stage, discarding
        the investigation behind the output; one rewrite usually suffices.
        """
        if cancel.requested:
            # The rewrite is a model call, and the person has asked to stop:
            # it is not asked for (DR-030). Returning rather than raising
            # still lets `_keep_ledger` keep work already in the user's files;
            # the stop is then seen by the next check.
            return None
        try:
            completion = agent.repair_output(prompt, result.content, complaint)
        except Exception:  # noqa: BLE001 - fall back to the ordinary retry
            return None
        if completion.has_tool_calls or not completion.content.strip():
            return None
        try:
            self._adopt(stage, completion.content, memory)
        except (RequirementsFormatError, ArtifactTooLargeError):
            return None
        emit.add_usage(completion.usage)
        emit.stage_repaired(stage, complaint)
        return replace(result, content=completion.content)

    def _keep_ledger(
        self,
        stage: StageSpec,
        result: AgentResult,
        complaint: str,
        memory: RequestMemory,
        emit: _Emitter,
    ) -> AgentResult | None:
        """Finish a stage that changed files but lost its ledger, without redoing it.

        Re-running Execute because its report lacked the ledger section threw
        away a stage that had already changed the user's files: the new
        attempt started cold, was told "none were made" when it saw nothing
        left to change, and on qwen3.5-4b one run did Execute four times in an
        hour (DR-085). The requirements are kept as `In Progress`, which claims
        nothing: the report and the changed files say what was done.
        """
        if (
            "In Progress" not in stage.allowed_statuses
            or not memory.requirements
            # A stage that changed nothing has no work to keep; run it again.
            or not memory.files_changed
        ):
            return None
        kept = [
            replace(item, status="In Progress", evidence="no status was reported")
            for item in memory.requirements
        ]
        content = (
            strip_requirements_section(result.content).strip()
            + "\n\n"
            + format_requirements(kept)
        )
        try:
            self._adopt(stage, content, memory)
        except (RequirementsFormatError, ArtifactTooLargeError):
            return None
        emit.stage_repaired(stage, f"{complaint} Kept the work; every requirement is In Progress.")
        return replace(result, content=content)

    def _call_stage(
        self,
        agent: StageAgent,
        stage: StageSpec,
        prompt: str,
        request: WorkflowRequest,
        emit: _Emitter,
    ) -> AgentResult:
        """Run one stage, forwarding its prose as it is produced.

        Streamed rather than blocking: on the hardware DR-015 targets a stage
        can run for minutes, and an interface with nothing to show through it
        is indistinguishable from one that has hung. DR-014 makes this free —
        a streamed round carries its own tool calls, so there is no second
        generation to pay for.
        """
        # Session history is projected into the first stage only. Later stages
        # work from canonical artifacts, not from conversation (DR-004).
        session_context = (
            list(request.session_context) if stage.name == self._stages[0] else None
        )
        stream = agent.stream(prompt, session_context=session_context)
        for chunk in stream:
            emit.stage_output(stage, chunk)
        result = stream.result
        assert result is not None, "an exhausted agent stream must produce a result"
        return result

    def _build_agent(
        self,
        stage: StageSpec,
        request: WorkflowRequest,
        memory: RequestMemory,
        bounds: WorkflowBounds,
        stop: CancelToken | None = None,
    ) -> StageAgent:
        """A fresh agent, and therefore a fresh registry and memory, per attempt.

        DR-004 requires a loopback re-invocation start with a clean
        ``AgentMemory`` so a retry does not inherit the reasoning that failed;
        DR-008 requires the registry be this instance's own.
        """
        tuning = request.tuning
        agent = StageAgent(
            stage,
            workspace=request.workspace,
            model=request.model,
            budget=ContextBudget.from_tuning(
                tuning.context, context_limit=request.context_limit
            ),
            approval_gate=request.approval_gate,
            approval_policy=request.approval_policy,
            events=request.events,
            max_tool_rounds=bounds.max_tool_rounds,
            cancel=stop if stop is not None else request.cancel,
            command_timeout=tuning.shell.command_timeout_seconds,
            max_edits_per_call=tuning.editing.max_edits_per_call,
            bounded_output=BoundedToolOutput(
                FileToolOutputStore(
                    request.workspace, max_artifacts=tuning.tool_output.max_artifacts
                ),
                max_chars=tuning.tool_output.max_chars,
            ),
            system_prompt_template=resolve_prompt(
                stage.name, stage.system_prompt, request.prompt_overrides
            ),
            processes=request.processes,
        )
        agent.original_request = request.prompt
        if agent.requires_changes and asks_for_no_changes(request.prompt):
            # "Explain it; do not change any files" routed to craft: telling
            # Execute it has changed nothing yet made qwen3.5-4b edit the file
            # it was told to leave alone (DR-085).
            agent.requires_changes = False
        if stage.can_write and stage.name != VALIDATE:
            # Validate's scratch scripts are not changes to the work.
            # Layered *over* whatever the stage's own guard installed, so a
            # stage-specific restriction still applies and only its accepted
            # writes are reported as changed files.
            _track_changes(agent, memory, request.journal)
            _track_commands(agent, memory)
        return agent

    def _adopt(
        self,
        stage: StageSpec,
        content: str,
        memory: RequestMemory,
        *,
        rescope: bool = False,
    ) -> None:
        """Make a stage's output canonical, or refuse it.

        Parsing happens *before* the artifact is stored, so a malformed ledger
        blocks that output from becoming canonical state rather than corrupting
        it (DR-005). *rescope* lets the requirement IDs change: only for a plan
        the reviewing person wrote or asked to have rewritten (DR-045) — a
        model may not drop or invent requirements on its own.

        A stage after Plan updates only each requirement's status and
        evidence: if it gives one other text, the plan's text is kept and the
        difference is noted in the stage's feedback, not refused (#6).
        """
        requirements: list[Requirement] | None = None
        text_kept: list[str] = []
        if stage.owns_ledger:
            requirements = parse_requirements(
                content, allowed_statuses=stage.allowed_statuses
            )
            if memory.requirements and not rescope:
                require_same_ids(list(memory.requirements), requirements)
                if stage.name != PLAN:
                    requirements, text_kept = keep_planned_text(
                        memory.requirements, requirements
                    )

        if stage.artifact:
            # The ledger is stripped from the stored artifact: RequestMemory
            # owns it in parsed form, and a second textual copy could drift.
            memory.put(stage.artifact, strip_requirements_section(content).strip())
        if requirements is not None:
            memory.requirements = tuple(requirements)
        memory.requirement_text_kept = tuple(text_kept)

    # -- prompting ------------------------------------------------------------

    def _stage_prompt(
        self,
        stage: StageSpec,
        request: WorkflowRequest,
        memory: RequestMemory,
        feedback: str,
        complaint: str,
    ) -> str:
        """Assemble one stage's input from canonical state only."""
        parts = [f"# Request\n\n{request.prompt}"]

        for name, heading in (
            ("design_doc", "Design decision (already made — implement against it)"),
            ("plan", "Implementation plan"),
            ("execution_summary", "What the implementation stage reported"),
        ):
            if name == stage.artifact or not memory.has(name):
                continue
            if not self._precedes(name, stage.name):
                continue
            parts.append(f"# {heading}\n\n{memory.get(name)}")

        if stage.name == VALIDATE:
            # DR-071: the change itself, so Validate neither re-reads the
            # files to find it nor takes Execute's word for it.
            changes = run_changes(request.journal, request.workspace)
            if changes.section:
                parts.append(changes.section)
            # DR-072: test output AutoSE recorded after the last edit, so a
            # passing run counts as a check without being run again.
            ran = commands_section(memory.commands_since_change)
            if ran:
                parts.append(ran)

        if memory.requirements and stage.owns_ledger:
            parts.append(
                "# Requirements ledger (carry these IDs forward exactly)\n\n"
                + format_requirements(list(memory.requirements))
            )

        if stage.name == EXECUTE and memory.has("plan"):
            # DR-069: the files the plan names, as they are now, so Execute
            # edits real paths and real text instead of guessing them.
            named = memory.get("plan") + "\n" + format_requirements(
                list(memory.requirements)
            )
            files = named_files_section(named, request.workspace)
            if files:
                parts.append(files)

        digest = memory.retry_digest(stage.name)
        if digest:
            parts.append(f"# Earlier attempts\n\n{digest}")
        if feedback:
            parts.append(
                "# Why this was sent back\n\n"
                f"{feedback}\n\nAddress this specifically."
            )
        if complaint:
            parts.append(
                "# Your last response was rejected\n\n"
                f"{complaint}\n\nProduce the output again, correctly this time."
            )
        return "\n\n".join(parts)

    def _precedes(self, artifact: str, stage_name: str) -> bool:
        """Whether the stage producing *artifact* runs before *stage_name*."""
        producer = next(
            (name for name, spec in STAGES.items() if spec.artifact == artifact), ""
        )
        if producer not in self._stages or stage_name not in self._stages:
            return False
        return self._stages.index(producer) < self._stages.index(stage_name)

    # -- verdict and bounds -----------------------------------------------------

    def _judge(self, report: str, memory: RequestMemory) -> Verdict:
        return derive_verdict(
            report,
            list(memory.requirements),
            available_targets=tuple(
                name for name in (DESIGN, PLAN, EXECUTE) if name in self._stages
            ),
        )

    def _check_time(
        self,
        clock: _Clock,
        bounds: WorkflowBounds,
        stage: str,
        iteration: int,
        memory: RequestMemory,
        request: WorkflowRequest,
    ) -> None:
        if clock.exhausted:
            raise self._out_of_time(bounds, stage, iteration, memory, request)

    @staticmethod
    def _out_of_time(
        bounds: WorkflowBounds,
        stage: str,
        iteration: int,
        memory: RequestMemory,
        request: WorkflowRequest,
    ) -> TimeBudgetExhausted:
        """The end of a run whose time budget ran out (DR-009), between stages
        or in the middle of one (#4). Like a stopped run's message (DR-030), it
        names what was kept and the files already changed, and nothing of a
        stage stopped in the middle, as a person's stop keeps nothing of it."""
        said = (
            f"The time budget ({describe_limit(bounds.time_budget, 'seconds')}) "
            f"ran out during the {stage} stage. The task is not complete. "
            + _what_was_kept(memory, request.review_words(), request.journal)
        )
        return TimeBudgetExhausted(said, stage=stage, iterations=iteration)

    @staticmethod
    def _check_cancelled(
        request: WorkflowRequest, stage: str, memory: RequestMemory
    ) -> None:
        """Unwind if the user has asked the run to stop (DR-030).

        Checked between stages, between stage attempts, and once more before
        a run is reported completed: points where no inference is in flight,
        so stopping costs nothing and every artifact already adopted is safe
        in `memory`.
        """
        cancel = request.cancel
        if cancel.requested:
            raise RunCancelled(
                _cancellation_message(
                    stage, memory, cancel.reason, request.review_words(), request.journal
                ),
                stage=stage,
                reason=cancel.reason,
            )

    def _index_of(self, stage: str) -> int:
        return self._stages.index(stage) if stage in self._stages else 0

    def _final_answer(self, memory: RequestMemory) -> str:
        """What the user reads: prose describing what was done.

        Deliberately prose only. The changed-file list is already a structured
        field on the outcome, and an Adapter renders it from there — putting it
        in the answer too renders it twice, and worse, promotes a file listing
        into session history (DR-004), where it would be replayed as
        conversational context on every later turn.
        """
        parts = [memory.get("execution_summary") or memory.get("plan")]
        if memory.requirements:
            parts.append(summarise(list(memory.requirements)))
        return "\n\n".join(part for part in parts if part).strip()


#: Prefix of a check script restored from an earlier validation pass. Restored
#: next to the new scripts, not in a subdirectory, so relative imports in them
#: still resolve.
EARLIER_CHECK_PREFIX = "earlier_"
_MAX_KEPT_CHECKS = 40
_MAX_KEPT_CHECK_BYTES = 64_000

EARLIER_CHECKS_NOTICE = (
    "Check scripts that earlier validation passes wrote are back in "
    f"`{VALIDATE_SCRATCH_DIRECTORY}/`, named `{EARLIER_CHECK_PREFIX}*`. The work "
    "has changed since they ran. Run every one of them again before writing "
    "new checks: a fix for one finding often breaks something an earlier pass "
    "confirmed. A check that passed before and fails now is a regression — "
    "fail the round and name it. A check can itself be wrong; judge any "
    "failure against the request, not against the check."
)

#: The same, for a re-check (#160): no stage has changed the work since the
#: previous validation pass, so it is not told that the work changed. A script
#: from a pass before the last Execute may still catch a regression the previous
#: pass did not run it to see, so that sentence stays.
RECHECK_CHECKS_NOTICE = (
    "Check scripts that earlier validation passes wrote are back in "
    f"`{VALIDATE_SCRATCH_DIRECTORY}/`, named `{EARLIER_CHECK_PREFIX}*`. No stage "
    "has changed the work since the previous validation pass. Run every one of "
    "them again before writing new checks. A check that passed in an earlier "
    "pass and fails now is a regression — fail the round and name it. A check "
    "can itself be wrong; judge any failure against the request, not against "
    "the check."
)


def _recheck(verdict: Verdict) -> Verdict:
    """Send a pass that left its unmet requirements unchecked to Validate again.

    The new pass is told which requirements to check. When the earlier pass
    failed the work with a reason, the new pass is told that reason as well
    (#7): the line alone cannot tell a defect it found ("returns None on empty
    input") from a note that it did not check ("R2 was not checked"), so the
    re-check is asked to confirm it, and a confirmed defect reaches Execute
    through that pass's own verdict. If the re-check checks nothing either, the
    reason reaches Execute as unconfirmed (`_with_unconfirmed`, #159).
    """
    feedback = (
        "The previous validation pass stopped before it confirmed these "
        "requirements: " + ", ".join(verdict.unmet) + ". Run a check for each "
        "of them first."
    )
    if verdict.reason:
        # Only a defect counts: the reason may just say what was not checked
        # ("R2 was not checked"), which stays true whatever the new pass finds.
        feedback += (
            " That pass also failed the work, saying: "
            + _as_sentence(verdict.reason)
            + " If that describes a defect in the work, check whether the work"
            " really has it, and fail the round on that ground only if it does."
        )
    return replace(verdict, target=VALIDATE, feedback=feedback)


def _unchecked_attempt(verdict: Verdict) -> str:
    """What a pass that checked nothing is recorded as, for the retry digest.

    A fact, not an instruction (#160): the digest is shown under "Do not repeat
    these approaches", where "Run a check for each of them first" would tell
    the re-check not to do what it is asked to do.
    """
    return "It did not check " + ", ".join(verdict.unmet) + "."


def _with_unconfirmed(
    verdict: Verdict, reason: str, earlier_unmet: Sequence[str] = ()
) -> Verdict:
    """*verdict*, from a re-check that also checked nothing, with the reason the
    pass before it gave, marked as unconfirmed (#159).

    Without it the defect the first pass named reaches Execute nowhere: the
    re-check's own feedback replaces it, and it is kept out of the retry digest.
    *earlier_unmet* is what that pass left unmet: any of it the re-check has
    since verified is named, since the reason may be about one of those.
    """
    reason = _as_sentence(reason.strip()) if reason.strip() else ""
    if not reason or reason == _as_sentence(verdict.reason.strip()):
        return verdict
    verified = [rid for rid in earlier_unmet if rid not in verdict.unmet]
    if verified:
        note = (
            " The re-check has since verified " + ", ".join(verified) + ", and did"
            " not check " + ", ".join(verdict.unmet) + "."
        )
    else:
        note = " Neither pass checked whether that is so."
    return replace(
        verdict,
        # Ended as a sentence: an Adapter that folds the blank line (the
        # dashboard's Checks tab) would otherwise run the two together.
        feedback=_as_sentence(verdict.feedback)
        + "\n\nThe validation pass before it also failed the work, saying: "
        + reason
        + note,
    )


def _as_sentence(text: str) -> str:
    """``text`` ending as a sentence: trailing commas, colons, semicolons and
    dashes dropped, and a full stop added unless it already ends in ``.``,
    ``?``, ``!`` or an ellipsis (inside closing quotes, brackets or Markdown
    emphasis too)."""
    text = text.rstrip(",;:-–— ")
    if text.rstrip(")]}\"'`*_”’»").endswith((".", "?", "!", "…")):
        return text
    return text + "."


def _keep_checks(workspace: Workspace, kept: dict[str, str]) -> None:
    """Remember the check scripts this validation pass wrote."""
    max_kept_check_bytes = setting("workflow.max_kept_check_bytes", _MAX_KEPT_CHECK_BYTES)
    try:
        if scratch_is_link(workspace):
            return
        root = workspace.root / VALIDATE_SCRATCH_DIRECTORY
        if not root.is_dir():
            return
        for path in sorted(root.iterdir()):
            # A link is not a check this pass wrote, and may point outside the
            # workspace (GHSA-3pfj-322f-pvrm).
            if (
                path.is_symlink()
                or not path.is_file()
                or path.name.startswith(EARLIER_CHECK_PREFIX)
            ):
                continue
            relative = path.relative_to(root).as_posix()
            if "/" in relative or path.stat().st_size > max_kept_check_bytes:
                continue
            if relative not in kept and len(kept) >= setting(
                "workflow.max_kept_checks", _MAX_KEPT_CHECKS
            ):
                continue
            # Read so that a link swapped in after the check is not followed.
            text = read_inside(
                path,
                workspace,
                max_kept_check_bytes,
                strict=True,
            )
            if text is not None:
                kept[relative] = text
    except Exception:  # noqa: BLE001, S110 - keeping checks must never fail the run
        pass


def _restore_checks(workspace: Workspace, kept: dict[str, str]) -> bool:
    """Put earlier passes' check scripts back; say whether any were restored."""
    if not kept:
        return False
    try:
        if scratch_is_link(workspace):
            return False
        root = workspace.root / VALIDATE_SCRATCH_DIRECTORY
        root.mkdir(parents=True, exist_ok=True)
        if scratch_is_link(workspace):
            return False
        for name, content in kept.items():
            _write_fresh(root / f"{EARLIER_CHECK_PREFIX}{name}", content)
    except Exception:  # noqa: BLE001 - restoring checks must never fail the run
        return False
    return True


def _write_fresh(path, content: str) -> None:
    """Write *content* to a new file at *path*, never through what is there.

    An entry already at *path* (a link a command made, or a hard link to a
    source file) is removed first, and the file is created exclusively and
    without following a link, so a restored check never lands in another
    file (GHSA-5944-p5v6-v4x2).
    """
    try:
        path.unlink()
    except FileNotFoundError:
        pass
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | getattr(os, "O_NOFOLLOW", 0)
    with os.fdopen(os.open(path, flags, 0o644), "w", encoding="utf-8") as handle:
        handle.write(content)


def _remove_scratch(workspace: Workspace) -> None:
    """Delete the validate stage's scratch scripts so they never ship.

    Only a real directory is removed. A `.autose-scratch` that is a link is
    left alone, and so is what it points to: `resolve` would follow it, and
    the removal would delete the target, files no journal recorded
    (GHSA-5944-p5v6-v4x2). The validate stage writes nothing through a link
    (`validate_scratch_guard`), so nothing of its own is left behind there.
    """
    try:
        if scratch_is_link(workspace):
            return
        shutil.rmtree(workspace.root / VALIDATE_SCRATCH_DIRECTORY, ignore_errors=True)
    except Exception:  # noqa: BLE001, S110 - cleanup must never fail the run
        pass


def _track_changes(
    agent: StageAgent, memory: RequestMemory, journal: ChangeJournal | None
) -> None:
    """Record what a stage changed: the path for the run, the content for undo.

    Wraps whatever handler the agent already holds rather than replacing it,
    so a stage-specific restriction underneath stays in force and only its
    *accepted* writes are recorded. A refused write returns an error string, which is how a
    refusal is told apart from a change.
    """
    # A write of the bytes the file already held is no change (#77), but it is
    # still an accepted write, which clears the commands kept (DR-072).
    track_changes(
        agent,
        journal,
        on_change=memory.note_file_changed,
        on_accept=lambda _path: memory.note_write(),
    )


def _track_commands(agent: StageAgent, memory: RequestMemory) -> None:
    """Keep each command that ran to the end, with its output (DR-072).

    Only a result ending in its exit code counts: a refusal, a timeout or a
    command left running in the background has no final output to judge.
    """
    if not agent.has_tool("run_command"):
        return

    def wrap(handler: Callable[..., str]) -> Callable[..., str]:
        # No default for `command`, as for `_reading_shell`: a call without one
        # fails to bind and counts as started nothing (#121).
        def recording(command: str, *args: object, **kwargs: object) -> str:
            result = handler(command, *args, **kwargs)
            if isinstance(result, str) and _FINISHED.search(result):
                memory.note_command(command, result)
            return result

        return recording

    agent.instrument("run_command", wrap)


#: The last line of a command `run_command` ran to the end.
_FINISHED = re.compile(r"(?:^|\n)Exit code: -?\d+$")


def _text_kept_feedback(ids: Sequence[str]) -> str:
    """The stage's feedback when its ledger gave requirements other text (#6)."""
    if not ids:
        return ""
    return f"{REQUIREMENT_TEXT_FIXED}: kept the planned text of {', '.join(ids)}"


def _revision_feedback(revision: str, memory: RequestMemory, executed: bool) -> str:
    """What Plan is told when the reviewer sends the plan back (DR-045).

    Before Execute nothing has been done. After it (a re-plan Validate asked
    for) the new plan has to start from what is on disk (#37).
    """
    if not executed and not memory.files_changed:
        return (
            "The person reviewing the plan asked for changes "
            f"before anything is done: {revision}"
        )
    done = (
        f"These files were already changed by this run: {', '.join(memory.files_changed)}."
        " Files a shell command changed are not listed; check the workspace."
        if memory.files_changed
        else "Execute has already run in this run; check the workspace for what it changed."
    )
    return f"The person reviewing the plan asked for changes: {revision}\n{done}"


def _cancellation_message(
    stage: str, memory: RequestMemory, reason: str, review: str,
    journal: ChangeJournal | None = None,
) -> str:
    """What the user reads when they stop a run themselves (DR-030).

    It names what survived, because that is the question a partial result
    raises: a `craft` run stopped during Execute still has its plan, and may
    have changed files. *review* says how to review or revert those, in the
    words of the Adapter that shows the message (`WorkflowRequest.review_words`):
    the terminal's `/diff` and `/undo` mean nothing on the dashboard (#105).
    """
    why = f" ({reason})" if reason else ""
    return (
        f"Stopped at your request during the {stage} stage{why}. "
        "The task is NOT complete. " + _what_was_kept(memory, review, journal)
    )


def _what_was_kept(
    memory: RequestMemory, review: str, journal: ChangeJournal | None = None
) -> str:
    """What a run that ended early kept: the artifacts, and the files already
    changed with how to review or revert them (DR-030; the time budget, #4).

    A file the run wrote back to what it held is not changed: the journal
    holds no change to it (#50), so it is not named, and the review words,
    which come from the journal, cover every file that is (DR-045, #207).
    """
    parts = [f"Kept so far: {', '.join(sorted(memory.artifacts)) or 'nothing yet'}."]
    files = [
        path for path in memory.files_changed if journal is None or journal.holds(path)
    ]
    if files:
        parts.append(f"{len(files)} file(s) were already changed: {', '.join(files)}.")
        if review:
            parts.append(review)
    return " ".join(parts)


def _recorded_changes(request: WorkflowRequest) -> tuple:
    """The journal's changes, or nothing when the caller supplied no journal."""
    return request.journal.changes if request.journal is not None else ()


def _bound_reason(exc: Exception) -> str:
    return (
        "time_budget_exhausted"
        if isinstance(exc, TimeBudgetExhausted)
        else "attempts_exhausted"
    )


class _Emitter:
    """Turns runner progress into events, and tallies usage along the way."""

    def __init__(self, events: EventSink, tier: str) -> None:
        self._events = events
        self._tier = tier
        from ..inference.types import Usage

        self.usage = Usage()
        #: The run's route as it happens (see ``WorkflowOutcome.route``).
        self.route: list[dict[str, str]] = []

    def add_usage(self, usage) -> None:
        from ..inference.types import Usage

        self.usage = Usage(
            prompt_tokens=self.usage.prompt_tokens + usage.prompt_tokens,
            completion_tokens=self.usage.completion_tokens + usage.completion_tokens,
        )

    def workflow_started(self, stages: Sequence[str], bounds: WorkflowBounds) -> None:
        # The normalised values, not the raw ``-1``: an Adapter rendering this
        # should not have to know the sentinel. `null` reads as "no limit" in
        # JSON, and `describe_limit` says it in words for a terminal.
        self._emit(
            "workflow_started",
            " → ".join(stages),
            tier=self._tier,
            stages=list(stages),
            max_validation_iterations=bounds.validation_iterations,
            time_budget_seconds=bounds.time_budget,
            unlimited=bounds.unlimited,
        )

    def stage_started(self, stage: StageSpec, *, iteration: int) -> None:
        self.route.append({"kind": "stage", "stage": stage.name, "title": stage.title})
        self._emit(
            "stage_started",
            stage.label,
            tier=self._tier,
            stage=stage.name,
            title=stage.title,
            iteration=iteration,
            tools=list(stage.tool_names),
        )

    def stage_output(self, stage: StageSpec, chunk: str) -> None:
        self._emit("stage_output_delta", chunk, tier=self._tier, stage=stage.name)

    def stage_retry(self, stage: StageSpec, attempt: int, reason: str) -> None:
        self._emit(
            "stage_retry",
            reason,
            tier=self._tier,
            stage=stage.name,
            attempt=attempt,
            reason=reason,
        )

    def stage_repaired(self, stage: StageSpec, reason: str) -> None:
        """A malformed output was rewritten in place instead of re-running the stage."""
        self._emit(
            "stage_repaired",
            reason,
            tier=self._tier,
            stage=stage.name,
            reason=reason,
        )

    def stage_finished(self, stage: StageSpec, result, memory: RequestMemory) -> None:
        self._emit(
            "stage_finished",
            stage.title,
            tier=self._tier,
            stage=stage.name,
            artifact=stage.artifact,
            content=memory.get(stage.artifact) if stage.artifact else "",
            requirements=list(as_payload(memory.requirements)),
            tokens=result.usage.total_tokens,
            feedback=_text_kept_feedback(memory.requirement_text_kept),
        )

    def verdict(
        self, verdict: Verdict, memory: RequestMemory, *, ends_run: bool = False
    ) -> None:
        self._emit(
            "validation_verdict",
            "rejected; the send-back cap is reached" if ends_run else verdict.describe(),
            tier=self._tier,
            passed=verdict.passed,
            overridden=verdict.overridden,
            target=verdict.target,
            ends_run=ends_run,
            unmet=list(verdict.unmet),
            feedback=verdict.feedback,
            requirements=summarise(list(memory.requirements)),
        )

    def plan_review_requested(self, review: PlanReview) -> None:
        self._emit(
            "plan_review_requested",
            "waiting for the plan to be reviewed",
            tier=self._tier,
            pass_number=review.pass_number,
            problem=review.problem,
        )

    def plan_reviewed(self, decision: PlanDecision, pass_number: int) -> None:
        self._emit(
            "plan_reviewed",
            decision.action,
            tier=self._tier,
            action=decision.action,
            pass_number=pass_number,
            feedback=decision.feedback,
        )

    def loopback(self, verdict: Verdict, used: int, cap: int | None) -> None:
        self.route.append(
            {
                "kind": "loopback",
                "stage": verdict.target,
                "detail": verdict.feedback,
                "unmet": ", ".join(verdict.unmet),
            }
        )
        self._emit(
            "loopback",
            f"back to {verdict.target} ({used}/{describe_limit(cap)})",
            tier=self._tier,
            target=verdict.target,
            iteration=used,
            cap=cap,
            feedback=verdict.feedback,
        )

    def workflow_finished(
        self, reason: str, elapsed: float, *, detail: str = ""
    ) -> None:
        self._emit(
            "workflow_finished",
            detail or reason,
            tier=self._tier,
            stop_reason=reason,
            succeeded=reason == "completed",
            elapsed_seconds=round(elapsed, 1),
        )

    def _emit(self, event_type: str, message: str = "", **data) -> None:
        self._events.emit(Event(type=event_type, message=message, data=data))
