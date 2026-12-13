/-
DR-064: The Terminals Panel Starts Things, and Says Who Started Each One.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Processes
import AutoSEModel.Dashboard.Queue
import AutoSEModel.Tools.Env

namespace AutoSE.DR.DR_064

/-- "the session sets this for the length of each turn with `ProcessManager.started_by`. A person is `{"by": "person"}`, plus `again_of` when the command was run again." (DR-064.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Processes.origins

/-- "The loopback addresses a command prints (`http://localhost…`, `127.0.0.1`, `0.0.0.0`, `[::]`) are kept, up to three, first seen first, with the "every address" hosts written as `localhost`." (DR-064.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Processes.links_kept

/-- "Background commands run with `PYTHONUNBUFFERED=1`, so a Python server's first line arrives when it is printed." (DR-064.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Env.background_unbuffered

/-- "`action: "ask"` sends the person's words to the chosen session (the focused one by default) as an ordinary Spark run, queued behind a run that is already working." (DR-064.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Facts.ask_runs_spark

/-- "A session is now titled by the first paragraph of its first request (`request_title`, used both for the rail and for stored sessions)" (DR-064.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Facts.title_first_paragraph

/-- "What that run executes is asked about like any other call (DR-012), so describing a command is never a way past the approval gate." (DR-064.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Queue.described_command_still_asked

/-- "`action: "start"` runs the command exactly as the person typed it, in the workspace, belonging to the chosen session, without asking: the person wrote it, as they would in their own terminal. A trailing `&` is accepted and dropped." (DR-064.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Processes.person_start

/-- "**Run again** starts a finished command anew, as the person, and clears the old row, so each command has one row. A command still running must be stopped first." (DR-064.c8) -/
def c8 : Prop := type_of% @AutoSE.Dashboard.Processes.run_again

/-- "Processes are still not saved: a restart stops them (DR-062), so their origin lasts only as long as the process does." (DR-064.c9) -/
def c9 : Prop := type_of% @AutoSE.Dashboard.Facts.processes_not_saved

/-- DR-064 decides: the Terminals panel starts commands as the person, records who started each one
(a person, a session's run, again of an earlier one), picks up the loopback addresses it prints,
and can ask a session to describe a command without that being a way past the approval gate;
processes are still not saved. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-064**, the headline. -/
@[dr_claim "DR-064"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Processes.origins, @AutoSE.Dashboard.Processes.links_kept, @AutoSE.Tools.Env.background_unbuffered, @AutoSE.Dashboard.Facts.ask_runs_spark, @AutoSE.Dashboard.Facts.title_first_paragraph, @AutoSE.Dashboard.Queue.described_command_still_asked, @AutoSE.Dashboard.Processes.person_start, @AutoSE.Dashboard.Processes.run_again, @AutoSE.Dashboard.Facts.processes_not_saved⟩

end AutoSE.DR.DR_064

