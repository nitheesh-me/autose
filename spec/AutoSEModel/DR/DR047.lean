/-
DR-047: Schedules, Watchers, and the Dashboard as a Long-Running Local Service.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-047.toml`, with their reasons:
* DR-047.c18: File-permission and service packaging behaviour of the host OS.
* DR-047.c19: Service installation and packaging, outside the logic model.
-/
import AutoSEModel.Approval.Bridge
import AutoSEModel.Dashboard.Automation
import AutoSEModel.Dashboard.Desk
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Queue
import AutoSEModel.DR.DR047Py

namespace AutoSE.DR.DR_047

/-- "As in cron, when both day fields are restricted, a day matching either is due." (DR-047.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Automation.either_day_field

/-- "An expression that is well formed but never fires (`0 0 31 2 *`) is refused when saved." (DR-047.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Automation.never_firing_refused

/-- "The next run counts from the last run (or from creation, or from being re-enabled). Runs missed while nothing was ticking collapse into one" (DR-047.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Automation.next_run_from_last

/-- "The **first check only records a baseline**." (DR-047.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Automation.first_check_baseline

/-- "`change` — the output differs from the previous check's;" (DR-047.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Automation.change_trigger

/-- "`failure` — the command failed *anew*: a non-zero exit after a success, or a failure whose output changed. A failure that persists unchanged does not start a run every interval." (DR-047.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Automation.failure_trigger

/-- "with `{exit_code}` and `{output}` (the last 4,000 characters) substituted by plain replacement, so braces in output or template need no escaping." (DR-047.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Automation.plain_replacement

/-- "A triggered prompt that cannot start yet is kept as `pending_prompt` and retried next tick without re-running the check, so a full desk does not lose an event." (DR-047.c8) -/
def c8 : Prop := type_of% @AutoSE.Dashboard.Automation.pending_kept_without_recheck

/-- "the same workspace-confinement checks as `run_command` (`refuse_escaping_command`: no absolute, home or parent paths, no `cd`) at save time and again at run time" (DR-047.c9) -/
def c9 : Prop := type_of% @AutoSE.Dashboard.Facts.watcher_command_checked

/-- "A command runs only if its digest was recorded when it was saved through the dashboard on this machine" (DR-047.c10) -/
def c10 : Prop := type_of% @AutoSE.Dashboard.Automation.untrusted_never_runs

/-- "Only a save that carries the command trusts it: pausing, resuming or renaming a watcher does not, so switching on a watcher that came in a pull never approves a command nobody read." (DR-047.c11) -/
def c11 : Prop := type_of% @AutoSE.Dashboard.Automation.only_command_save_trusts

/-- "The store compares the file's modification time and size before every read and write, so a `git pull` or a hand edit while the dashboard runs is picked up instead of being overwritten by the next save." (DR-047.c12) -/
def c12 : Prop := type_of% @AutoSE.Dashboard.Facts.every_access_fresh

/-- "An approval-required call in it is denied immediately, with the reason "unattended run: `<tool>` needs a person; run it from the dashboard to approve it", instead of being parked for the usual fifteen minutes. The only exception is a dashboard started with `--yes`" (DR-047.c13) -/
def c13 : Prop := type_of% @AutoSE.Dashboard.Queue.unattended_never_asks

/-- "A prompt a person sends into such a session afterwards is attended, and its approvals reach the browser as usual." (DR-047.c14) -/
def c14 : Prop := type_of% @AutoSE.Dashboard.Queue.person_prompt_is_attended

/-- "An unreadable file is reported in `problems` and kept as `automation.json.unreadable` rather than overwritten." (DR-047.c15) -/
def c15 : Prop := type_of% @AutoSE.Dashboard.Automation.unreadable_never_lost

/-- "finished unattended sessions that are not focused are closed first (they are on disk, DR-026); a session the person opened is never closed for this. If there is still no room the run is skipped with `skipped: desk full …` and stays due." (DR-047.c16) -/
def c16 : Prop := type_of% @AutoSE.Dashboard.Desk.make_room_spares_person

/-- "A schedule whose previous run is still working is skipped rather than started beside itself." (DR-047.c17) -/
def c17 : Prop := type_of% @AutoSE.Dashboard.Automation.no_run_beside_itself

/-- "A kept copy is never replaced either. While an earlier copy is still there, a later one is kept as `automation.json.unreadable.2`, `.3`, and so on: the first such name not taken." (DR-047.c20) -/
def c20 : Prop := type_of% @AutoSE.Dashboard.Automation.kept_copy_never_replaced

/-- "No rule answers a call in an unattended run, not even one the session holds itself: `_ask` refuses before it reads any rule, and the dashboard refuses to add a rule to such a session while its run is going (409)." (DR-047.c21) -/
def c21 : Prop := type_of% @AutoSE.Approval.Bridge.no_rule_for_an_unattended_run

/-- DR-047 decides: the dashboard runs prompts on a schedule (cron, a day due when either
restricted day field matches, a never-firing expression refused, missed runs collapsed into one, a
run still working skipped) or when a watcher's command output changes or fails anew (the first
check only a baseline, the output substituted plainly, a prompt that cannot start yet kept and
retried); a watcher's command is confined like `run_command` and runs only if a save through the
dashboard on this machine trusted it; an unattended run has every call needing approval denied at
once, with no rule answering it, a person's later prompt is attended, and room is made by closing
only finished unattended sessions; and the store picks up outside edits and keeps an unreadable
file under a new name, never overwriting one. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c17) ∧ (c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8) ∧ (c9 ∧ c10 ∧ c11) ∧ (c13 ∧ c21 ∧ c14 ∧ c16) ∧ (c12 ∧ c15 ∧ c20)

/-- **DR-047**, the headline. -/
@[dr_claim "DR-047"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Dashboard.Automation.either_day_field, @AutoSE.Dashboard.Automation.never_firing_refused, @AutoSE.Dashboard.Automation.next_run_from_last, @AutoSE.Dashboard.Automation.no_run_beside_itself⟩, ⟨@AutoSE.Dashboard.Automation.first_check_baseline, @AutoSE.Dashboard.Automation.change_trigger, @AutoSE.Dashboard.Automation.failure_trigger, @AutoSE.Dashboard.Automation.plain_replacement, @AutoSE.Dashboard.Automation.pending_kept_without_recheck⟩, ⟨@AutoSE.Dashboard.Facts.watcher_command_checked, @AutoSE.Dashboard.Automation.untrusted_never_runs, @AutoSE.Dashboard.Automation.only_command_save_trusts⟩, ⟨@AutoSE.Dashboard.Queue.unattended_never_asks, @AutoSE.Approval.Bridge.no_rule_for_an_unattended_run, @AutoSE.Dashboard.Queue.person_prompt_is_attended, @AutoSE.Dashboard.Desk.make_room_spares_person⟩, ⟨@AutoSE.Dashboard.Facts.every_access_fresh, @AutoSE.Dashboard.Automation.unreadable_never_lost, @AutoSE.Dashboard.Automation.kept_copy_never_replaced⟩⟩

end AutoSE.DR.DR_047

