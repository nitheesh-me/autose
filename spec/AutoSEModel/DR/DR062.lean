/-
DR-062: Commands That Keep Running Are Started, Watched and Stopped by AutoSE.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-062.toml`, with their reasons:
* DR-062.c2: OS signal and process-group behaviour of the host runtime.
* DR-062.c10: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.
* DR-062.c11: Superseded by DR-048's amendment of 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): a standing yes covers the exact command it was given for (DR-048.c11-c14), so this rule of matching no longer applies.
* DR-062.c14: Signal handling and interpreter exit hooks belong to the host runtime.
* DR-062.c16: Depends on host operating-system capabilities.
* DR-062.c17: Windows job-object semantics of the host OS.

DR-062.c10 and c11 (how a background command is matched) were superseded by DR-048's
amendment: stated as written and refuted (`background_matching_superseded`).
-/
import AutoSEModel.Approval.Rules
import AutoSEModel.Approval.OfferClaims
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Processes

namespace AutoSE.DR.DR_062

/-- "The last 2,000 lines of its output are kept, readable again from a cursor; a line still being written (a prompt, a progress bar) is shown but not counted." (DR-062.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Processes.output_tail

/-- "One session may have eight running at once" (DR-062.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Processes.at_most_eight

/-- "A command that exits but leaves something running in its group that still holds its output (`./start.sh` that runs `node server.js &`) still counts as running — against the limit of eight too: it can be stopped, and it cannot be cleared from the list until it has been" (DR-062.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Processes.leftovers_count

/-- "A command ending in a lone `&` (optionally starting with `nohup`), or any command called with the new `background: true` argument." (DR-062.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Processes.background_when_asked

/-- "Only a trailing `&` counts — `a & b` is still run as before. In `a; b &` the whole line goes to the background, not only `b`." (DR-062.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Processes.only_trailing_ampersand

/-- "The workspace checks run first, on the command as written. Without a manager (a caller with no session) such a command is refused rather than left to hang. A plain command behaves exactly as before." (DR-062.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Processes.checks_first

/-- "Neither needs approval: reading output runs nothing, and stopping can only reach a process this session started under a `run_command` call that was itself approved" (DR-062.c8) -/
def c8 : Prop := type_of% @AutoSE.Dashboard.Processes.output_and_stop_ungated

/-- "the stage's tool binding supplies the manager (not the executor), and a model-supplied `processes` argument is dropped like `workspace` is." (DR-062.c9) -/
def c9 : Prop := type_of% @AutoSE.Dashboard.Facts.binding_supplies_manager

/-- "`Session.close` stops everything the session started, and refuses any background command after it" (DR-062.c12) -/
def c12 : Prop := type_of% @AutoSE.Dashboard.Processes.close_stops_all

/-- "The dashboard calls it when a session is closed, when a config reload or an unattended run replaces sessions, and on shutdown; the terminal app and the headless runner call it on the way out." (DR-062.c13) -/
def c13 : Prop := type_of% @AutoSE.Dashboard.Facts.closers_stop_processes

/-- "The manager emits `process_started`, `process_exited`, `process_ended` (what an exited command left running has gone too, so a list fetched at the exit does not go on counting it) and `process_cleared` through the session's event sink." (DR-062.c15) -/
def c15 : Prop := type_of% @AutoSE.Dashboard.Processes.ended_told_once

/-- "a model-supplied `processes` argument is dropped like `workspace` is" (DR-062.c18) -/
def c18 : Prop := type_of% @AutoSE.Dashboard.Facts.model_processes_dropped

open AutoSE.Approval in
/-- "An allowance judges the command without its trailing `&` and leading `nohup` …, so `npm run
dev &` … is covered only by `npm run dev`." (DR-062.c10, as written; superseded by DR-048's
2026-12-12 amendment). -/
def backgroundJudgedWithoutAmp : Prop :=
  (standingFor noUrl { tool := "run_command", command := some "npm run dev &" }
    [⟨"run_command", "npm run dev"⟩]).isSome

open AutoSE.Approval in
/-- "Everything else DR-048, DR-050 and DR-052 refuse is still refused (`rm … &`, a redirect …)"
(DR-062.c11, as written): no standing yes for `rm x &` or `ls > out.txt`. -/
def backgroundRiskStillOnce : Prop :=
  ["rm x &", "ls > out.txt"].all
    fun c => (offerFor noUrl { tool := "run_command", command := some c }).toOption.isNone

/-- Both fail of the amended code: a standing yes covers exactly the command it was given for. -/
theorem background_matching_superseded :
    ¬ backgroundJudgedWithoutAmp ∧ ¬ backgroundRiskStillOnce := by
  refine ⟨?_, ?_⟩
  · unfold backgroundJudgedWithoutAmp; decide +kernel
  · unfold backgroundRiskStillOnce; decide +kernel

/-- DR-062 decides: a command ending in a lone `&`, or called with `background: true`, runs in the
background under the session's process manager, after the workspace checks on the command as
written, and is refused when there is no manager; a session runs at most eight, a command that
left something holding its output still counting, keeps their last 2,000 lines readable from a
cursor and reports each start, exit and end; reading output and stopping need no approval, and the
manager comes from the stage's tool binding, never from the model's arguments; and closing,
replacing or shutting down a session stops everything it started. -/
def spec : Prop := (c5 ∧ c6 ∧ c7) ∧ (c1 ∧ c3 ∧ c4 ∧ c15) ∧ (c8 ∧ c9 ∧ c18) ∧ (c12 ∧ c13)

/-- **DR-062**, the headline. -/
@[dr_claim "DR-062"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Dashboard.Processes.background_when_asked, @AutoSE.Dashboard.Processes.only_trailing_ampersand, @AutoSE.Dashboard.Processes.checks_first⟩, ⟨@AutoSE.Dashboard.Processes.output_tail, @AutoSE.Dashboard.Processes.at_most_eight, @AutoSE.Dashboard.Processes.leftovers_count, @AutoSE.Dashboard.Processes.ended_told_once⟩, ⟨@AutoSE.Dashboard.Processes.output_and_stop_ungated, @AutoSE.Dashboard.Facts.binding_supplies_manager, @AutoSE.Dashboard.Facts.model_processes_dropped⟩, ⟨@AutoSE.Dashboard.Processes.close_stops_all, @AutoSE.Dashboard.Facts.closers_stop_processes⟩⟩

end AutoSE.DR.DR_062

