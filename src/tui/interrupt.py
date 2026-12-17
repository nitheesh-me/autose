"""Turning ctrl-c into a graceful stop, and a second one into an abort (DR-030).

DR-030 removed the round and token caps that used to end a long run on their
own, which makes ctrl-c load-bearing rather than an escape hatch: it is now the
normal way a user says "that's enough". Killing the turn outright is the wrong
response to that, because it throws away the draft the model has written, the
artifacts the finished stages produced, and the summary of what was already
changed on disk — exactly what someone stopping a long run wants to see.

So the first ctrl-c asks the session to stop (``Session.request_stop``) and
lets the turn unwind through :class:`logic.errors.RunCancelled`, which reports
a partial outcome the same way any other stop reason does. A second ctrl-c is
read as "I meant now": the default ``KeyboardInterrupt`` is restored and
raised, and the caller's existing handler deals with it.

Both terminal Adapters use this — the interactive app and the JSON one — which
is the only reason it is a module rather than eight lines inside `app.py`.
"""

from __future__ import annotations

import os
import select
import signal
import sys
import threading
from collections.abc import Callable, Iterator
from contextlib import contextmanager
from typing import Any, TextIO

__all__ = ["release_input_on_termination", "stop_on_interrupt"]

# How long a SIGTERM or SIGHUP may go unhandled before the main thread is
# taken to be stuck in the line editor. A handled signal runs in microseconds.
STUCK_AFTER_SECONDS = 0.5


@contextmanager
def stop_on_interrupt(
    request_stop: Callable[[], bool],
    *,
    announce: Callable[[bool], None] | None = None,
) -> Iterator[None]:
    """Install the two-stage ctrl-c handler for the duration of the block.

    *request_stop* is called on the first ctrl-c — ``Session.request_stop``,
    which returns whether it was the first such request. *announce* is then
    called with that answer, so an Adapter can tell the user what will happen
    ("stopping after this step; ctrl-c again to abort") instead of leaving a
    keypress looking ignored.

    A no-op where signal handling is unavailable — off the main thread, or on a
    platform that refuses the handler — rather than a failure: the caller's
    plain ``KeyboardInterrupt`` path is still there underneath.
    """
    if threading.current_thread() is not threading.main_thread():
        yield
        return

    asked = False

    def handler(signum: int, frame) -> None:
        nonlocal asked
        if asked:
            # Second press: restore the default so even this handler cannot
            # swallow a third one, then let the exception fly.
            signal.signal(signal.SIGINT, previous)
            raise KeyboardInterrupt
        asked = True
        first = request_stop()
        if announce is not None:
            announce(first)

    try:
        previous = signal.signal(signal.SIGINT, handler)
    except (ValueError, OSError):  # pragma: no cover - platform dependent
        yield
        return

    try:
        yield
    finally:
        signal.signal(signal.SIGINT, previous)


@contextmanager
def release_input_on_termination(stream: TextIO | None = None) -> Iterator[None]:
    """Let SIGTERM and SIGHUP end the app even while it waits at the prompt.

    Wrapped inside :func:`logic.common.processes.exit_cleanly_on_termination`,
    whose Python handler turns either signal into ``SystemExit`` (DR-062). A
    Python handler only runs when the main thread gets back to Python, and at
    the prompt the main thread is inside GNU readline (``input()``). Once the
    terminal hangs up, readline's wait loops on a terminal that is always
    "ready" and never returns, so the handler never runs: closing the window
    left the app at 100% CPU, deaf to SIGTERM, with nothing it started stopped
    (nitheesh-me/autose#95).

    So a small thread hears each signal through :func:`signal.set_wakeup_fd`,
    which the C-level handler writes to whatever the main thread is doing. If
    the Python handler has not run shortly after, and *stream* has hung up,
    the main thread is stuck in the line editor: the thread hands it a pipe
    holding one newline in place of *stream*. The line editor finishes the
    line and returns, and the pending handler runs at once. Its ``SystemExit``
    then unwinds through the ``finally`` that stops what the run started.

    A live terminal is never swapped, however long the handler takes (a DNS
    lookup that retries its own wait, say): the app may still need it, to put
    the terminal back out of cbreak mode on the way out.

    A no-op off the main thread, where the platform has no
    ``pthread_sigmask`` or ``poll`` (Windows, which has no SIGHUP either), or
    where a wakeup fd is already in use by someone else.
    """
    signals = [s for s in (signal.SIGTERM, getattr(signal, "SIGHUP", None)) if s is not None]
    if (
        threading.current_thread() is not threading.main_thread()
        or not hasattr(signal, "pthread_sigmask")
        or not hasattr(select, "poll")
    ):
        yield
        return
    target = stream if stream is not None else sys.stdin
    handled = threading.Event()
    wrapped: dict[int, Any] = {}

    def marking(signum: int, frame) -> None:
        handled.set()
        original = wrapped[signum]
        if callable(original):
            original(signum, frame)

    read_end, write_end = os.pipe()
    os.set_blocking(write_end, False)
    try:
        previous_fd = signal.set_wakeup_fd(write_end, warn_on_full_buffer=False)
    except ValueError:  # pragma: no cover - not the main thread after all
        os.close(read_end)
        os.close(write_end)
        yield
        return
    if previous_fd != -1:
        # Someone else listens on the wakeup fd (an event loop): leave it be.
        signal.set_wakeup_fd(previous_fd)
        os.close(read_end)
        os.close(write_end)
        yield
        return
    for signum in signals:
        current = signal.getsignal(signum)
        if callable(current):
            wrapped[signum] = current
            signal.signal(signum, marking)

    def watch() -> None:
        # Never take these signals here: the kernel must deliver them to the
        # main thread, whose wait they interrupt.
        signal.pthread_sigmask(signal.SIG_BLOCK, signals + [signal.SIGINT])
        while True:
            try:
                data = os.read(read_end, 64)
            except OSError:
                return
            if not data:
                return
            for signum in data:
                if (
                    signum in wrapped
                    and not handled.wait(STUCK_AFTER_SECONDS)
                    and _hung_up(target)
                ):
                    _unstick(target)
                    return

    watcher = threading.Thread(target=watch, name="autose-release-input", daemon=True)
    watcher.start()
    try:
        yield
    finally:
        signal.set_wakeup_fd(previous_fd)
        for signum, original in wrapped.items():
            if signal.getsignal(signum) is marking:
                signal.signal(signum, original)
        os.close(write_end)  # the watcher reads end-of-file and returns
        watcher.join(timeout=STUCK_AFTER_SECONDS * 2)
        os.close(read_end)


def _hung_up(stream: TextIO) -> bool:
    """Whether *stream*'s terminal has hung up (the window was closed)."""
    try:
        poller = select.poll()
        poller.register(stream.fileno(), select.POLLIN)
        events = poller.poll(0)
    except (OSError, ValueError, AttributeError):  # pragma: no cover - no fd
        return False
    return any(mask & (select.POLLHUP | select.POLLERR) for _, mask in events)


def _unstick(stream: TextIO) -> None:
    """Make the main thread's wait in the line editor return to Python.

    The line editor gets, in place of the dead terminal, a pipe holding one
    newline: it reads it, finishes the line and returns, and the Python
    handler that has been pending since the signal runs at once. (Interrupting
    the wait with another signal is not enough: one that lands before the wait
    has begun again is lost, and the app then waits for ever.) The write end
    stays open for the rest of the process: a pipe with no writer reads as
    end-of-file, which the line editor spins on as it did on the terminal.
    """
    try:
        unstick_read, unstick_write = os.pipe()
        os.write(unstick_write, b"\n")
        os.dup2(unstick_read, stream.fileno())
        os.close(unstick_read)
    except (OSError, ValueError, AttributeError):  # pragma: no cover - no fd
        pass
