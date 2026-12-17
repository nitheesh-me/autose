/-
DR-070: A Failed Write Sent Again Is Refused, and a Third Send Ends the Call.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Tools.FailedWrite
import AutoSEModel.AgentLoop.SelfCheck
import AutoSEModel.DR.DR070Py

namespace AutoSE.DR.DR_070

/-- "The loop records each write that fails, keyed on its tool and arguments, the same way the read-only repeat guard keys on them." (DR-070.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.FailedWrite.recorded_under_repeat_key

/-- "**First send:** it runs and fails as before." (DR-070.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.FailedWrite.first_send_runs

/-- "**Second send:** it is not run." (DR-070.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.FailedWrite.second_send_refused

/-- "**Third send:** it is refused the same way, and the call ends after that round as a stall does. An `agent_stalled` event names the write, and the model is asked once for its answer with tools removed" (DR-070.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.FailedWrite.third_send_ends

/-- "The record is cleared when any write succeeds and whenever a shell command runs, because either may change what the same write would now do. Reads and git queries do not clear it." (DR-070.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.FailedWrite.record_cleared_only_by_what_can_change_files

/-- "A write the user denies at an approval prompt is never recorded: its result is a denial, not an error, so the user is asked again if the model resends it." (DR-070.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.FailedWrite.denial_not_recorded

/-- "A failing write sent twice with a different, equally wrong argument is not caught by this guard. The six-round guard still catches it." (DR-070.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.FailedWrite.varied_write_caught_by_stall_guard

/-- "The refusal states only facts the loop has checked: the same call failed before, and no file has changed since." (DR-070.c8) -/
def c8 : Prop := type_of% @AutoSE.Tools.FailedWrite.refusal_states_checked_facts

/-- "The record also keeps what the failed write's file held when it failed, and a later send is refused only while the file still holds it." (DR-070.c9) -/
def c9 : Prop := type_of% @AutoSE.Tools.FailedWrite.resend_refused_only_while_file_same

/-- "It is asked once to send the whole file with `write_file` instead" (DR-070.c10) -/
def c10 : Prop := type_of% @AutoSE.AgentLoop.SelfCheck.rewrite_offered_once

/-- DR-070 decides: a failed write sent again unchanged, while the file still holds what it held
then and nothing has run or written since, is not run; a third send ends the call as a stall,
except that a stage that must change files is first offered a full rewrite, once; the refusal states only what the loop checked, and a denied write is never recorded. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10

/-- **DR-070**, the headline. -/
@[dr_claim "DR-070"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.FailedWrite.recorded_under_repeat_key, @AutoSE.Tools.FailedWrite.first_send_runs, @AutoSE.Tools.FailedWrite.second_send_refused, @AutoSE.Tools.FailedWrite.third_send_ends, @AutoSE.Tools.FailedWrite.record_cleared_only_by_what_can_change_files, @AutoSE.Tools.FailedWrite.denial_not_recorded, @AutoSE.Tools.FailedWrite.varied_write_caught_by_stall_guard, @AutoSE.Tools.FailedWrite.refusal_states_checked_facts, @AutoSE.Tools.FailedWrite.resend_refused_only_while_file_same, @AutoSE.AgentLoop.SelfCheck.rewrite_offered_once⟩

end AutoSE.DR.DR_070

