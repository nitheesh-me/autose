/-
DR-031: The Dashboard Holds Several Sessions at Once, Each With Its Own Turn.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Dashboard.Desk
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Queue

namespace AutoSE.DR.DR_031

/-- "**One turn per session; as many sessions as the desk holds, each generating independently.**" (DR-031.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Desk.sessions_run_independently

/-- "`MAX_OPEN_SESSIONS` is 6." (DR-031.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Desk.desk_never_exceeds_six

/-- "Frames about the dashboard rather than one session carry `"session": ""` explicitly rather than omitting the field." (DR-031.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Facts.dashboard_frames_name_no_session

/-- "**Never refused, whatever is running:** opening, resuming, focusing and reading a session; reading changes, knowledge and diagnostics; and answering an approval." (DR-031.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Desk.never_refused_for_running

/-- "**Refused for that session only:** a second prompt into it (409 — the `Session` race the old flag was really protecting against), and changing its tier, model, or history while it works." (DR-031.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Desk.busy_session_refuses_changes

/-- "**Refused while *any* session is running:** `undo`, and a config reload." (DR-031.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Desk.undo_reload_need_quiet_desk

/-- "every open session is closed and one fresh one is opened." (DR-031.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Desk.reload_rebuilds_desk

/-- "A second run starting in a workspace where one is already going publishes a `concurrent` frame" (DR-031.c8) -/
def c8 : Prop := type_of% @AutoSE.Dashboard.Desk.concurrent_frame

/-- "Closing a *running* session is refused with a reason ("stop it first") rather than dropping it" (DR-031.c9) -/
def c9 : Prop := type_of% @AutoSE.Dashboard.Desk.close_running_refused

/-- "Closing the last one opens a fresh session, so the dashboard is never left with nothing to type into." (DR-031.c10) -/
def c10 : Prop := type_of% @AutoSE.Dashboard.Desk.close_last_opens_fresh

/-- "Deleting a stored session that is open is likewise refused before the file goes." (DR-031.c11) -/
def c11 : Prop := type_of% @AutoSE.Dashboard.Desk.delete_open_refused

/-- "DR-012 is unchanged and still decides the outcome: unanswered is denied, at the same timeout, per session." (DR-031.c12) -/
def c12 : Prop := type_of% @AutoSE.Dashboard.Queue.unanswered_denied_per_session

/-- DR-031 decides: the dashboard holds up to six sessions, each with one turn of its own, all
generating at once; gating is per session: reading, opening, focusing and answering an approval
are never refused, a second prompt or a tier, model or history change is refused only for the
session that is running, and undo and a config reload only while any session runs, a reload then
closing every session and opening one fresh; a running session cannot be closed, nor an open one
deleted, and closing the last opens a new one; frames name their session, or carry an empty one
when they are about the dashboard; a second run in the same workspace is announced; and approvals
keep DR-012's outcome, per session. -/
def spec : Prop := (c1 ∧ c2) ∧ (c4 ∧ c5 ∧ c6 ∧ c7) ∧ (c9 ∧ c10 ∧ c11) ∧ (c3 ∧ c8 ∧ c12)

/-- **DR-031**, the headline. -/
@[dr_claim "DR-031"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Dashboard.Desk.sessions_run_independently, @AutoSE.Dashboard.Desk.desk_never_exceeds_six⟩, ⟨@AutoSE.Dashboard.Desk.never_refused_for_running, @AutoSE.Dashboard.Desk.busy_session_refuses_changes, @AutoSE.Dashboard.Desk.undo_reload_need_quiet_desk, @AutoSE.Dashboard.Desk.reload_rebuilds_desk⟩, ⟨@AutoSE.Dashboard.Desk.close_running_refused, @AutoSE.Dashboard.Desk.close_last_opens_fresh, @AutoSE.Dashboard.Desk.delete_open_refused⟩, ⟨@AutoSE.Dashboard.Facts.dashboard_frames_name_no_session, @AutoSE.Dashboard.Desk.concurrent_frame, @AutoSE.Dashboard.Queue.unanswered_denied_per_session⟩⟩

end AutoSE.DR.DR_031

