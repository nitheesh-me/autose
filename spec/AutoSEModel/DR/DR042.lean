/-
DR-042: Open Sessions Are Tabs, and Each Session Queues Prompts Sent While It Works.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-042.toml`, with their reasons:
* DR-042.c8: Dashboard tab rendering in browser code.
-/
import AutoSEModel.Dashboard.Queue
import AutoSEModel.Outcome

namespace AutoSE.DR.DR_042

/-- "`POST /api/prompt` with `queue: true` into a session that is working appends the prompt to that session's queue instead of being refused; without the flag the answer is still a 409, now saying a prompt can be queued." (DR-042.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Queue.queue_flag_appends

/-- "When a turn ends, the bridge starts the next queued prompt itself, so the queue advances with no browser open." (DR-042.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Queue.clean_end_starts_next

/-- "`POST /api/queue` removes or moves an item, clears the queue, or resumes it." (DR-042.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Queue.queue_actions

/-- "one `Session` still runs one turn at a time, and the queue only decides when the next one starts." (DR-042.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Queue.never_starts_while_running

/-- "After a turn the user stopped, or one that failed, the queue is **held**, not advanced" (DR-042.c5) -/
def c5 : Prop := type_of% @AutoSE.Outcome.stopped_or_failed_turn_holds

/-- "If the next prompt is refused when it is due to start, it goes back to the front and the queue is held." (DR-042.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Queue.refused_next_goes_back

/-- "A queued prompt is run with the tier it was queued with, chosen before the previous turn's outcome was known." (DR-042.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Queue.queued_tier_kept

/-- DR-042 decides: each open session queues prompts sent while it works and starts the next one
itself when a turn ends, one turn at a time, each with the tier it was queued with; the queue can
be edited and resumed, and after a stop, a failure or a refused start it is held, not advanced. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7

/-- **DR-042**, the headline. -/
@[dr_claim "DR-042"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Queue.queue_flag_appends, @AutoSE.Dashboard.Queue.clean_end_starts_next, @AutoSE.Dashboard.Queue.queue_actions, @AutoSE.Dashboard.Queue.never_starts_while_running, @AutoSE.Outcome.stopped_or_failed_turn_holds, @AutoSE.Dashboard.Queue.refused_next_goes_back, @AutoSE.Dashboard.Queue.queued_tier_kept⟩

end AutoSE.DR.DR_042

