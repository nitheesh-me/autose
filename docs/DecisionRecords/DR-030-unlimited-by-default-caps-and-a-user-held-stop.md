# DR-030: Every Cap Is Unlimited by Default, and the User Holds the Stop

- **Status:** Accepted
- **Date:** 2026-08-31
- **Decision owners:** AutoSE maintainers
- **Scope:** `src/logic/limits.py`, `src/logic/common/cancel.py`, `src/logic/tuning.py`, the agent loop, the staged runner, and every Adapter. **Amends DR-009 — the mechanism stands, the defaults invert. Does not supersede it.** **Amended 2026-12-02: session memory's two counts take `0` literally (§1).** **Amended 2026-12-07: a stop asked for during a call that does not look at the token is seen when it returns, and a stopped run is never reported as completed (§4, #5).** **Amended 2026-12-11: a stage that fails for the same reason five times in a row stops, and retries after the first are paced (Negative consequences, #130).** **Amended 2026-12-11: `search_files` matches in a child process with time limits (§3, GHSA-p6jh-83vx-6xxf).** **Amended 2026-12-12: what varies with the model's output in a complaint does not make a new reason (Negative consequences, #161).** **Amended 2026-12-12: a model argument cannot set a configured cap (§3, GHSA-r238-5fvh-pr53); scope adds `src/logic/common/execution.py`.**

## Context

AutoSE shipped with a cap on nearly every loop it has: 30 tool-calling rounds
per agent call (40 for `forge`), 3 validation loopbacks, 2 format retries, a
one-hour wall clock, 20 edits per call, 200 output tokens for the classifier.
Each was a reasonable guess, and every one of them was sized — implicitly —
against the way a large hosted model works.

DR-015 commits AutoSE to local-first inference, which means the models it
actually runs against are small. A 7B model does the same job in a different
shape: it reads one file per round where a frontier model reads four, it
searches before it is sure what it is looking for, it gets a ledger format
wrong and fixes it when shown the parser's complaint. None of that is failure
— it is how the target model works — and all of it spends the exact resource
these caps meter.

The result was the failure mode a cap is supposed to prevent, inverted. A
`round_cap` stop did not catch a runaway loop; it interrupted correct work two
reads from finishing, threw away the context that work had gathered, and
reported a partial draft as "stopped early". A three-attempt format cap failed
whole requests over a heading a fourth attempt would have got right. The caps
were not protecting the user from the model; they were protecting the model
from finishing.

DR-009 anticipated part of this. It considered "let the workflow run until a
human manually cancels it" and rejected it **as the only safeguard**, on the
grounds that an unattended run could otherwise consume unbounded time. That
reasoning is sound and is not being reversed. What has changed is the
evidence about which default is right: for an attended, local, interactive run
— which is what AutoSE is — the number that stops the work is far more often
wrong than the person watching it.

There was also no stop to hold. `ctrl-c` raised `KeyboardInterrupt` through the
turn, which discarded the draft, the finished stages' artifacts, and the
summary of what had already been written to disk. The dashboard had nothing at
all: a turn runs on a worker thread, and the browser could only wait.

## Decision

### 1. `-1` means unlimited, in one place

`src/logic/limits.py` owns the convention: a config file writes `-1`, which
normalises to `None` internally, which is what enforcing code branches on. Any
negative value reads the same way, so `-1` is a convention to document rather
than a sentinel to match exactly. `counted(limit)` gives a loop that either
stops at a count or never stops, so a caller writes one `for` either way.
`describe_limit` renders a cap for a person as a number or as the word
"unlimited", so no user-facing string ever prints `-1`.

Zero is treated as unlimited for a *duration* (a budget of no seconds is not a
budget, it is a run that could never start) and clamped up to the minimum for a
*count* (a stage allowed no attempts cannot answer). **Amended (2026-12-02):**
Session memory's two counts, `max_history_exchanges` and `max_summary_chars`,
are the exception: their minimum is zero, since a session that remembers no
exchange still works, and only leaving them unset picks the default.
**Amended (2026-12-07, #10):** The classifier's `max_history_messages` is a third
such count: `0` sends no history at all, since a classification needs only the
request, and `-1` sends the whole history.

### 2. The caps that decide *how long AutoSE works* default to unlimited

`max_tool_rounds`, `max_validation_iterations`, `max_format_retries` and
`time_budget_seconds` are `-1` for every tier. `max_edits_per_call` and the
classifier's `max_output_tokens` accept `-1` and keep small defaults, since
they refuse work rather than end it.

Every one stays configurable per tier, which is the point of leaving the
`tuning:` sections in place: "cap `spark` at 10 rounds, let `forge` run all
night" is a config file, not a code change. An unattended context — CI, a cron
job, a shared runner — is expected to put numbers back, and the example config
says so where the numbers are.

### 3. The caps that decide *what fits in one request* keep real defaults

The context budget (DR-010/DR-022), tool-output bounding (DR-011), session
memory (DR-004) and `command_timeout_seconds` are unchanged, and each accepts
`-1` for a repo that knows better. This is the line that makes the decision
coherent: those caps are not judgements about when to give up, they are
physical constraints of the model being served. Turning off tool-output
bounding does not let a small model work longer, it overflows the window it
was working in.

Two are called out because turning them off is genuinely risky, and the code
says so where it is set:

- `context.max_history_rounds` only applies when the served window is
  *unknown*. With nothing to measure against, a runtime that silently
  truncates from the front takes the system prompt with it (DR-022), and this
  cap is the only thing in the way.
- `shell.command_timeout_seconds` is one place a stop cannot reach:
  nothing checks the cancel token while a subprocess blocks.
  **Amended (2026-12-11, GHSA-p6jh-83vx-6xxf):** `search_files` was another,
  with no limit at all. It ran the model's pattern in AutoSE's own process,
  and Python's `re` holds every thread while a pattern backtracks, for hours
  on an unlucky line. It now matches in a child process, which is killed
  after `SEARCH_STALL_SECONDS` (5 s) without progress, or after
  `SEARCH_TIMEOUT_SECONDS` (60 s) in all. Like the shell's timeout, these limits
  bound a wait that a stop cannot cut short: a stop asked for while a search
  matches is seen within 60 s. Listing the files first is not limited.

**Amended (2026-12-12, GHSA-r238-5fvh-pr53):** The caps were bound to the handlers with `functools.partial`, whose keywords a call's own override, and the executor passed every argument the model sent but `workspace` and `processes`: `run_command{"timeout": -1}` lifted the timeout and `edit_file{"max_edits_per_call": -1}` the batch limit, and the approval prompt did not show either. A configured cap holds against the model's arguments: the executor refuses, before the approval gate, any argument a tool's schema does not offer, so a call cannot set `run_command`'s `timeout`, `edit_file`'s `max_edits_per_call`, `read_file`'s `max_chars` or `process_output`'s `wait` for itself. A bound a tool's schema does offer (`fetch_url`'s `max_chars`) stays the model's to choose, within the output bound (DR-011). A command's own `timeout N` (up to 600 s) is DR-085's decision, unchanged, and a command run in the background (DR-062) has no time limit, as before (`start_in_background` is given none).

### 4. A cooperative stop, held by whoever is driving

`logic.common.cancel.CancelToken` is a thread-safe, resettable flag with a
reason attached. A session owns one for its lifetime and clears it at the start
of every turn. The agent loop checks it before each round and between tool
calls; the staged runner checks it between stages and between stage attempts.
Every check is at a point where no inference is in flight, so stopping costs
nothing and everything already produced is intact.

**Amended (2026-12-07, #5):** Some model calls block without looking at the
token: a reply that is not streamed, the one reply the agent loop asks for with
tools removed after a stall, and a format repair. A stop asked for during one of
them is seen when it returns. The agent loop does not ask for the reply without
tools once a stop is asked for, and the staged runner does not start a format
repair. A reply that did arrive is the stage's output and is kept like any
finished stage's. The staged runner checks the token before it retries a stage
whose reply was unusable, and once more before it reports a run as completed;
`spark` checks it before it reports how its run ended. A run the person stopped
is never reported as completed, and a stopped stage is not retried.

Stopping unwinds through `logic.errors.RunCancelled` and produces a
`stop_reason` of `"cancelled"` carrying the partial answer, the artifacts each
finished stage wrote, the changed-file list, and the change journal `/undo`
reverts from (DR-024). Per DR-009 it is **not** a success — `succeeded` stays
false and the JSON adapter still exits non-zero — but it is reported as the
user's choice rather than as a fault.

Cooperative rather than an exception thrown from outside, for three reasons:
what has been done stays done; one mechanism serves a signal handler, an HTTP
request on another thread, and a test calling `request()`; and a
`threading.Event` is visible across threads, which is the only way the
dashboard's request reaches a turn already running on a worker.

### 5. Every Adapter offers it

- **Terminal:** the first `ctrl-c` asks the session to stop and renders the
  partial outcome; a second aborts as before. Two stages, because with no caps
  left `ctrl-c` is now the normal way to end a long run, not an escape hatch.
- **Dashboard:** two Stop controls, both posting to `/api/interrupt` — one on
  the live card's head strip, beside the elapsed clock, because that is what
  the user is looking at when they decide they have seen enough; and one in the
  composer, standing *in the send button's place* while a turn runs, because a
  long run's card scrolls out of view and the composer does not. Neither sits
  next to a disabled "Working…" button, which is what made the first attempt
  unfindable. The pending state survives a reconnect, so a reopened tab does
  not offer a button that has already been pressed.

  This also fixed a bug it exposed: the page learned a turn had started from
  the `busy` frame but never wrote it to `state.running`, and the server only
  broadcasts a full state frame when a turn *ends*. So every control that reads
  `state.running` — the composer, the tier and model pickers, the presence
  label, and the new Stop button — saw `false` for the whole run.
- **JSON (DR-027):** `SIGINT` asks the turn to stop, so a piped run still emits
  a well-formed `result` line a script can act on.

## Consequences

### Positive

- The models AutoSE is built for get to finish. A tool loop past 30 rounds, or
  a fourth attempt at a ledger, is no longer an artificial failure.
- Stopping keeps the work. A user who ends a long run gets the draft, the
  artifacts, the file list and `/undo` — which is strictly more than the old
  `KeyboardInterrupt` left them with.
- One convention, one module. "Is this configured value a bound or does it mean
  don't stop?" is answered in `limits.py` rather than at a dozen call sites.
- The bounds are still there, still tested, still per tier. Restoring the old
  behaviour is a config file, and an unattended deployment can do exactly that.

### Negative

- **An unattended run can now run indefinitely.** This is the real cost, and it
  is not mitigated in code by design — it is mitigated by configuration and by
  saying so plainly in the example config. A CI job that does not set bounds
  can burn a runner.
- A genuinely stuck model — one that returns an empty turn or a malformed
  ledger forever — now loops until someone stops it, where before it failed on
  its own. The nudge cap (DR-019) stays bounded at 2 for this reason, but it
  only covers silence, not a persistently wrong format.

  **Amended (2026-12-11, #130):** Left like that, a model that answers at once
  and never writes the ledger was asked thousands of times a second until
  someone pressed Stop. With `max_format_retries` unset, a stage whose attempt
  fails for the same reason five times in a row fails as a typed stage failure
  (DR-009), and the message names the reason. An attempt fails when its reply
  is refused or when it ends incomplete, as an empty turn does. An attempt cut
  off by a configured `max_tool_rounds` is not counted, since it may still be
  making progress, and the count starts again after it. Two failures have the
  same reason when the complaint is the same once case is ignored, runs of
  whitespace count as one space and whitespace at either end is dropped, or
  when both name the same missing section. A model whose failures change
  reason from one attempt to the next is not stopped: it still loops until
  someone stops it. Every retry after the first waits one second first, so a
  model that answers at once gets about one attempt a second, and a stop
  during the wait ends the run without waiting it out. The first retry is not
  delayed, and five attempts still leave room for the fourth attempt at a
  ledger this decision was made for. A configured `max_format_retries` allows
  the same number of attempts and gives the same message as before, and the
  same-reason stop does not apply to it.

  **Amended (2026-12-12, #161):** A model whose ledger line was malformed a
  little differently each time was never stopped, since the complaint quotes
  the line. What varies with the model's output in a complaint does not count:
  two complaints of the same kind have the same reason whatever they quote,
  when the kind is a malformed ledger line, a duplicate requirement ID or
  changed requirement IDs; two that an artifact is over the size limit have
  the same reason when they name the same artifact, whatever its length; and
  two that refuse a requirement's status have the same reason when they name
  the same requirement and the same allowed statuses, whatever status they
  quote.
- Every enforcement site now branches on `int | None` instead of `int`. The
  normalising helpers keep that in one shape, but it is more type surface than
  a plain integer cap.
- `stop_reason` gains a value every Adapter has to render, and a run that ends
  well can now end in four distinct not-a-success ways.

### Mitigations

- The example config leads with the `-1` convention, says what stops a run
  instead, and tells an unattended deployment to put numbers back.
- `WorkflowBounds.unlimited` and the `workflow_started` event report the
  effective bounds as normalised values (`null` for unlimited) rather than the
  sentinel, so an Adapter never has to know about `-1`.
- Elapsed time is still measured and reported when there is no time budget, so
  a long run is visible even though it is not bounded.

## Alternatives considered

### Raise the caps instead of removing them

Rejected. It moves the number without fixing the problem: any figure large
enough for a 3B model reading a large repository is large enough that hitting
it is a pathology, not a budget — at which point it is not doing the work a cap
is for, and it still cuts off the one task that legitimately needs more.

### Keep the caps and make them adaptive (scale by model size, window, or observed rate)

Rejected as speculative. It needs a model of how much work a request should
take, which AutoSE does not have and cannot get cheaply, and it would fail in
the same direction — an unusual task looks like a runaway loop to any
heuristic. A person watching is a better judge and is already present.

### Keep `KeyboardInterrupt` as the stop and skip the token

Rejected. It cannot reach the dashboard's worker thread at all, and it
guarantees the loss of exactly what the user wanted to see: an interrupt
arriving mid-write leaves no reliable partial outcome, no artifacts, and no
journal to revert.

### Make every cap unlimited, including the context and tool-output bounds

Rejected. Those caps exist because a served context window is finite, and
DR-022 records what happens when a request exceeds one: some runtimes truncate
from the front instead of refusing, silently dropping the system prompt. That
is a failure the user cannot see, which is worse than a cap they can configure.

### Add a per-run `--max-rounds` flag instead of config

Rejected as the primary surface, not as an idea. The request this decision came
from was explicitly "anyone who wants it should only need to edit the config",
and a flag would have to be passed on every invocation to have the same effect.
DR-021 already makes `.autose/config.yaml` the place a repo's behaviour is
committed and shared.
