"""The non-interactive Adapter: one prompt in, JSON out (DR-027).

A second Adapter over the same ``logic.session.Session``, and the reason it
exists is not only that scripts want JSON. DR-002 claims the terminal
interface is a *thin* adapter with no business logic in it; a second,
completely different presentation over the identical facade is the only way to
actually test that claim, and it found the places where it was not yet true.

Every line written to stdout is one JSON object, newline-delimited, so a
consumer can process the stream as it arrives rather than waiting for a whole
document. Events pass through as they are emitted; the last line is always a
single ``result`` (or ``error``) object.

Nothing here decides anything. It serialises what ``logic`` emits and returns
an exit code derived from the outcome the session reported — including DR-009's
rule that a run which hit a bound is not a success, and DR-030's that a run
someone stopped is not either, which shows up here as a non-zero exit rather
than as prose a script would have to parse.
"""

from __future__ import annotations

import json
import signal
import sys
import threading
from dataclasses import replace
from pathlib import Path
from typing import Any, TextIO

from logic import __version__
from logic.common.events import CallbackEventSink, Event, EventSink
from logic.common.processes import exit_cleanly_on_termination
from logic.common.sandbox import auto_approval_notice
from logic.config import load_config
from logic.errors import AutoSEError, ConfigurationError, MalformedToolCallError
from logic.persistence import SESSIONS_DIRECTORY, FileSessionStore, SessionRecord
from logic.session import Session, failure_message, setup_from_config
from logic.tiers import SPARK

from .interrupt import stop_on_interrupt

__all__ = ["run_headless", "EXIT_OK", "EXIT_INCOMPLETE", "EXIT_CONFIGURATION"]

#: The turn completed.
EXIT_OK = 0
#: The run finished but did not complete — a bound was hit, a stage failed, no
#: runtime was available. DR-009: never reported as success.
EXIT_INCOMPLETE = 1
#: AutoSE could not be configured or started at all.
EXIT_CONFIGURATION = 2


def run_headless(
    prompt: str,
    *,
    config_path: str | Path | None = None,
    workspace: str | Path | None = None,
    auto_approve: bool = False,
    authorized_by: str = "",
    tier: str | None = None,
    resume: str | None = None,
    stream: TextIO | None = None,
) -> int:
    """Run one prompt, writing newline-delimited JSON. Returns an exit code."""
    out = stream or sys.stdout
    write = _writer(out)

    if not prompt.strip():
        write({"type": "error", "error": "no prompt given", "kind": "usage"})
        return EXIT_CONFIGURATION

    try:
        config = load_config(config_path, workspace_root=workspace)
    except ConfigurationError as exc:
        write({"type": "error", "error": str(exc), "kind": "configuration"})
        return EXIT_CONFIGURATION

    if workspace is not None or auto_approve:
        # DR-012: unattended approval stays a deliberate, attributed opt-in
        # even when no human is watching — arguably especially then.
        config = replace(
            config,
            workspace_root=Path(workspace) if workspace is not None else config.workspace_root,
            auto_approve=config.auto_approve or auto_approve,
            auto_approve_authorized_by=(
                config.auto_approve_authorized_by or authorized_by or "--json --yes"
            ),
        )

    write(
        {
            "type": "started",
            "version": __version__,
            "workspace": str(config.resolve_workspace_root()),
            "prompt": prompt,
            "auto_approve": config.auto_approve,
        }
    )
    for message in config.warnings:
        write({"type": "warning", "message": message})
    unconfined = auto_approval_notice() if config.auto_approve else None
    if unconfined:
        write({"type": "warning", "message": unconfined})

    def open_session() -> Session | int:
        """The session, or the exit code once the stream has its error line."""
        setup = setup_from_config(config)
        if not setup.is_ready:
            for message in setup.warnings:
                write({"type": "error", "error": message, "kind": "no_runtime"})
            return EXIT_INCOMPLETE
        for message in setup.warnings:
            write({"type": "warning", "message": message})

        store = FileSessionStore(config.resolve_workspace_root() / SESSIONS_DIRECTORY)
        record = _resume_record(store, resume)
        if resume and record is None:
            write(
                {
                    "type": "error",
                    "error": f"no stored session matches '{resume}'",
                    "kind": "no_session",
                }
            )
            return EXIT_CONFIGURATION

        events: EventSink = CallbackEventSink(lambda event: write(_event(event)))
        return Session.from_setup(
            setup,
            events=events,
            # DR-012: with no approval interface attached, the default gate
            # refuses. That is the correct posture for an unattended run —
            # `--yes` is how a caller opts out, deliberately and on the record.
            approval_gate=None,
            default_tier=tier or SPARK,
            auto_classify=tier is None,
            store=store,
            resume=record,
        )

    # DR-027: a stream that has started ends with its one terminal line, even
    # when setting up takes seconds (discovery, a resumed session) and is
    # stopped or fails on the way (#34). DR-062: from here until the last line,
    # a `kill` is an ordinary exit; while setting up, a ctrl-c is the default
    # KeyboardInterrupt, as nothing runs yet.
    with exit_cleanly_on_termination():
        try:
            opened = open_session()
        except BaseException as exc:  # every ending gets its line
            setup_failure, propagate = _failure(exc)
            write(setup_failure, last=True)
            if propagate is not None:
                raise
            return EXIT_CONFIGURATION if isinstance(exc, AutoSEError) else EXIT_INCOMPLETE
        if isinstance(opened, int):
            return opened
        session = opened

        turn = None
        failure: dict[str, str] | None = None
        # Raised again once the stream has its error line: the shell still sees a
        # signal's exit status, and an unexpected error its traceback.
        reraise: BaseException | None = None
        # DR-030: with no caps to stop it, a piped run needs an ordered shutdown
        # too — SIGINT asks the turn to stop and still emits a proper `result` line
        # (with `stop_reason: cancelled` and whatever was changed), so a script can
        # act on a stopped run instead of parsing a broken stream. A second SIGINT
        # aborts. It stays in force until the last line is written, as does the
        # ordinary exit on a `kill` (DR-062): a second ctrl-c or kill while
        # background commands are being stopped must not cut the stream short
        # either (DR-027, #34).
        # Cleared before the handler goes in, so a SIGINT just after it is
        # this turn's stop, not wiped by the turn's own clear (#96).
        session.clear_stop()
        with stop_on_interrupt(session.request_stop):
            try:
                turn = session.run(prompt, tier=tier, stop_armed=True)
            except BaseException as exc:  # noqa: BLE001 - every ending gets its line
                failure, reraise = _failure(exc)
            try:
                # DR-062: one prompt, one process: nothing it started is left
                # behind. Before the last line, which is the result or the error:
                # stopping emits `process_exited` events of its own.
                session.close()
            except BaseException as late:  # noqa: BLE001 - as above
                late_failure, late_reraise = _failure(late)
                failure = failure or late_failure
                reraise = reraise or late_reraise
            if failure is None:
                try:
                    write(_result(turn, session), last=True)
                except BaseException as exc:  # noqa: BLE001 - as above
                    failure, reraise = _failure(exc)
            if failure is not None:
                write(failure, last=True)

    if reraise is not None:
        raise reraise
    if failure is not None or turn is None:
        return EXIT_INCOMPLETE
    return EXIT_OK if turn.succeeded else EXIT_INCOMPLETE


def _failure(exc: BaseException) -> tuple[dict[str, str], BaseException | None]:
    """The terminal `error` line for how the run ended, and what to raise again.

    AutoSE's own errors and a second ctrl-c end the run with exit 1, as before.
    A signal (SIGTERM, SIGHUP: ``SystemExit``) and anything unexpected are
    raised again once the line is written, so the exit status and the
    traceback are what they would have been (DR-027, #34).
    """
    if isinstance(exc, MalformedToolCallError):
        # Its message is the advice the model is given; the failed turn's
        # answer says it for the person (#123).
        return {"type": "error", "error": failure_message(exc), "kind": type(exc).__name__}, None
    if isinstance(exc, AutoSEError):
        return {"type": "error", "error": _text(exc), "kind": type(exc).__name__}, None
    if isinstance(exc, KeyboardInterrupt):
        return {"type": "error", "error": "interrupted", "kind": "interrupted"}, None
    if isinstance(exc, SystemExit):
        return {"type": "error", "error": _ended_by(exc), "kind": "terminated"}, exc
    return {"type": "error", "error": _text(exc), "kind": type(exc).__name__}, exc


def _text(exc: BaseException) -> str:
    """``str(exc)``, which is the exception's own code and may itself raise."""
    try:
        return str(exc) or type(exc).__name__
    except Exception:  # noqa: BLE001 - a hostile __str__ must not end the stream
        return type(exc).__name__


def _ended_by(exc: SystemExit) -> str:
    """Why the run ended, for an exit raised during the turn."""
    code = exc.code if isinstance(exc.code, int) else None
    if code is not None and code > 128:
        try:
            return f"terminated by {signal.Signals(code - 128).name}"
        except ValueError:
            pass
    return f"exited with status {exc.code}"


# -- serialisation ------------------------------------------------------------


def _writer(out: TextIO):
    """One JSON object per line, flushed, so a consumer can read as it goes.

    Events also arrive from other threads — a background command's exit is
    told by the thread that waits for it (DR-062) — so a line is written
    whole under a lock, and nothing is written after the one marked *last*:
    the result or the error stays the last line however late an event is.

    A ctrl-c runs its handler on the main thread, between bytecodes, possibly
    in the middle of a write; the handler asks the turn to stop, which emits a
    `stop_requested` event, which comes back here. That nested write must
    neither block on the lock its own thread holds (the run would hang) nor
    cut into the line being written: it waits its turn, and is written right
    after that line, unless that line was the last (#34).
    """
    lock = threading.RLock()
    finished = False
    writing = False
    deferred: list[tuple[str, bool]] = []

    def emit(line: str, last: bool) -> None:
        nonlocal finished, writing
        with lock:
            if writing:
                # Re-entered from a signal handler on this same thread: no
                # other thread can be inside the lock now.
                deferred.append((line, last))
                return
            writing = True
            try:
                while not finished:
                    finished = last
                    try:
                        out.write(line + "\n")
                    except Exception:
                        # An encoder fails before anything goes out (a cp1252
                        # pipe given an emoji), so this was not the last line:
                        # the caller's error line still can be. (A non-blocking
                        # stdout can fail partway; the error line then follows
                        # a cut line, where before there was only the cut
                        # line.) A signal (`SystemExit`, `KeyboardInterrupt`)
                        # may have cut the line short, and nothing follows that.
                        finished = False
                        raise
                    try:
                        out.flush()
                    except (OSError, ValueError):  # pragma: no cover - closed stream
                        pass
                    if not deferred:
                        break
                    # `pop` takes a deferred line in one step: a handler that
                    # runs around it either lands before (and is taken next)
                    # or after (and is still in the list).
                    line, last = deferred.pop(0)
            finally:
                writing = False
            # Deferred after the loop's last look, before `writing` was
            # cleared: write it now (or drop it, after the last line).
            while deferred:
                emit(*deferred.pop(0))

    def write(payload: dict[str, Any], *, last: bool = False) -> None:
        try:
            line = json.dumps(payload, ensure_ascii=False, default=str)
        except Exception:  # noqa: BLE001 - see below
            # A payload that will not serialise must not take down the run, and
            # the escape hatch is wider than it looks: `default=str` calls the
            # object's own `__str__`, which is arbitrary code and can raise
            # anything at all. Catching only TypeError/ValueError would let a
            # tool result with a hostile repr kill the stream.
            line = json.dumps(
                {"type": "warning", "message": "an event could not be serialised"}
            )
        emit(line, last)

    return write


def _event(event: Event) -> dict[str, Any]:
    return {
        "type": "event",
        "event": event.type,
        "message": event.message,
        "data": dict(event.data),
        "timestamp": event.timestamp,
    }


def _result(turn, session: Session) -> dict[str, Any]:
    return {
        "type": "result",
        "ok": turn.succeeded,
        "tier": turn.tier,
        "stop_reason": turn.stop_reason,
        "answer": turn.answer,
        "session_id": session.session_id,
        "files_changed": list(turn.files_changed),
        "changes": [_change(change) for change in turn.changes],
        "usage": {
            "prompt_tokens": turn.usage.prompt_tokens,
            "completion_tokens": turn.usage.completion_tokens,
            "total_tokens": turn.usage.total_tokens,
        },
        "classification": (
            {
                "tier": turn.classification.tier,
                "source": turn.classification.source,
                "detail": turn.classification.detail,
            }
            if turn.classification is not None
            else None
        ),
    }


def _change(change) -> dict[str, Any]:
    """A change as metadata plus a diff — never the raw before/after bytes.

    A consumer wants to know what happened, and a diff says that in a form
    both a human and a patch tool can read. Emitting both halves verbatim
    would put whole file contents on stdout, which is a different feature.
    """
    added, removed = change.stats
    return {
        "path": change.path,
        "kind": change.kind,
        "tool": change.tool,
        "added": added,
        "removed": removed,
        "restorable": change.restorable,
        "diff": change.diff(),
    }


def _resume_record(store: FileSessionStore, resume: str | None) -> SessionRecord | None:
    if not resume:
        return None
    return store.latest() if resume == "latest" else store.resolve(resume)
