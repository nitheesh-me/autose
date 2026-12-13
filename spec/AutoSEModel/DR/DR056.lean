/-
DR-056: A Session's Queue Is Saved With It and Comes Back Held.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Session.Queue
import AutoSEModel.Session.Store
import AutoSEModel.DR.DR056Py

namespace AutoSE.DR.DR_056

/-- "It is written whenever the queue changes (a request is added, moved, removed, cleared, started, or put back after a refused start), so what is on disk is never behind what is on screen." (DR-056.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.Queue.disk_never_behind

/-- "A record without the field loads with an empty queue; the format version does not change." (DR-056.c2) -/
def c2 : Prop := type_of% @AutoSE.Session.Queue.missing_queue_is_empty

/-- "the bridge hands the list over with `keep_queue`, which saves at once, and every later save of the session (after a turn, on a rename) keeps it. A terminal session resumed from the same file keeps the queue untouched" (DR-056.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Queue.later_saves_keep_queue

/-- "`Session.persist` therefore takes a lock, so the two saves happen one after the other. The bridge saves the queue with its own lock held, so changes reach the file in the order they were made." (DR-056.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.Queue.saves_serialised

/-- "its queue comes back **held**: nothing starts by itself." (DR-056.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.Queue.reopened_queue_held

/-- "Resume runs the requests in order, as before." (DR-056.c6) -/
def c6 : Prop := type_of% @AutoSE.Session.Queue.resume_runs_in_order

/-- "Closing a session on purpose keeps its saved queue; it comes back held when the session is reopened." (DR-056.c7) -/
def c7 : Prop := type_of% @AutoSE.Session.Queue.close_keeps_queue

/-- "Deleting the session deletes its queue with it." (DR-056.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.Queue.delete_takes_queue

/-- "A closed session is still pruned past the store's cap of 50 (DR-026), queue and all." (DR-056.c9) -/
def c9 : Prop := type_of% @AutoSE.Session.Store.sessions_pruned_most_recent

/-- "each waiting request's id, prompt, tier and when it was queued." (DR-056.c10) -/
def c10 : Prop := type_of% @queued_request_fields

/-- DR-056 decides: a session's prompt queue is saved with it on every change, without racing the
turn's own save, and comes back held, so nothing starts by itself; resuming runs it in order,
closing keeps it, deleting or pruning the session removes it, and an old record loads with an
empty queue. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10

/-- **DR-056**, the headline. -/
@[dr_claim "DR-056"]
theorem holds : spec :=
  ⟨@AutoSE.Session.Queue.disk_never_behind, @AutoSE.Session.Queue.missing_queue_is_empty, @AutoSE.Session.Queue.later_saves_keep_queue, @AutoSE.Session.Queue.saves_serialised, @AutoSE.Session.Queue.reopened_queue_held, @AutoSE.Session.Queue.resume_runs_in_order, @AutoSE.Session.Queue.close_keeps_queue, @AutoSE.Session.Queue.delete_takes_queue, @AutoSE.Session.Store.sessions_pruned_most_recent, queued_request_fields⟩

end AutoSE.DR.DR_056

