"""The cooperative stop signal every long-running loop watches (DR-030).

DR-030 removes the caps that used to guarantee a run terminated on its own, so
something has to take their place: the person driving it. That is this object.
An Adapter hands one :class:`CancelToken` to the session; the agent loop and
the staged runner check it at the points where stopping is cheap and the work
so far is still worth keeping — between rounds, between tool calls, between
stages — and unwind with a partial result rather than throwing the turn away.

Why cooperative rather than an exception thrown at the loop from outside:

* **What has been done stays done.** A stop between rounds keeps the draft the
  model has written, the artifacts earlier stages produced, and the change
  journal that ``/undo`` needs (DR-024). Killing the thread mid-write keeps
  none of that reliably.
* **One mechanism, every Adapter.** The TUI sets it from a signal handler, the
  dashboard from an HTTP request on another thread, a test by calling
  ``request()``. None of them needs to know how a stage is implemented.
* **It cannot be missed.** ``threading.Event`` makes the flag visible across
  threads without a lock at each read, which is what lets the dashboard's
  request reach a turn already running on a worker thread.

A token is reusable: :meth:`clear` resets it, so a session arms one token once
and clears it at the start of every turn instead of rebuilding the plumbing.

**A ctrl-c can land inside it (#96).** The TUI calls :meth:`request` from a
signal handler, which runs on the main thread between any two bytecodes,
including while the main thread is itself inside :meth:`clear` or
:attr:`reason`. So nothing the main thread does here may hold a lock that
:meth:`request` then waits for: not this token's lock, and not the lock inside
``threading.Event`` that ``Event.clear()`` takes. Hence :meth:`clear` swaps in
a fresh request in one assignment instead of clearing the old one, the reason
travels with the request it belongs to, and the lock, kept only so two threads
asking at once agree on which was first, is re-entrant.
"""

from __future__ import annotations

import threading

__all__ = ["CancelToken"]


class _Request(threading.Event):
    """One turn's stop: the flag, and the reason the first request gave."""

    def __init__(self) -> None:
        super().__init__()
        self.reason = ""


class CancelToken:
    """A thread-safe, resettable "please stop" flag with a reason attached."""

    __slots__ = ("_event", "_lock")

    def __init__(self) -> None:
        self._event = _Request()
        # Re-entrant: a ctrl-c handler may run on the thread that holds it.
        self._lock = threading.RLock()

    def request(self, reason: str = "") -> bool:
        """Ask the run to stop. Returns whether *this* call was the first.

        The return value is what lets an Adapter escalate: the first ctrl-c
        asks politely and gets ``True``, a second one gets ``False`` and can
        abort outright instead of appearing to do nothing.
        """
        with self._lock:
            # The request this call lands on, read once: a `clear` the call
            # interrupted may swap in a new one after it returns (#96).
            current = self._event
            first = not current.is_set()
            if first:
                current.reason = reason.strip()
                current.set()
        return first

    def clear(self) -> None:
        """Re-arm the token, discarding any earlier request.

        One assignment, with no lock held: a ctrl-c landing before it is
        discarded with the rest (as a press just before the turn is, DR-030.c8),
        and one landing after it stands, with its reason (#96).
        """
        self._event = _Request()

    @property
    def requested(self) -> bool:
        """Whether a stop has been asked for and not yet cleared."""
        return self._event.is_set()

    @property
    def reason(self) -> str:
        """Why the stop was asked for, or ``""`` when no reason was given."""
        return self._event.reason

    @property
    def cause(self) -> str:
        """What stopped the run when it was not the person: ``""`` here.

        A stage's token in a run with a time budget says ``"time_budget"``
        once the budget has run out (DR-009, #4), so the stop can be worded
        as the budget's, not as one the person asked for.
        """
        return ""

    def wait(self, timeout: float | None = None) -> bool:
        """Block until a stop is requested, or *timeout* elapses.

        For a caller that would otherwise sleep — a poller, a queue wait —
        so it wakes on a stop instead of after its next tick. It waits on the
        current request; a :meth:`clear` after it starts does not wake it.
        """
        return self._event.wait(timeout)

    def __bool__(self) -> bool:
        return self._event.is_set()

    def __repr__(self) -> str:  # pragma: no cover - diagnostics only
        state = f"requested {self.reason!r}" if self.requested else "armed"
        return f"<CancelToken {state}>"
