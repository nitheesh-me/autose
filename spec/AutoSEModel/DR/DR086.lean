/-
DR-086: Commands Run in a Sandbox.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-086.toml`, with their reasons:
* DR-086.c12: Start-up output of three front ends and the dashboard's warnings; tested by tests/test_no_sandbox_allowances.py.

Amended by GHSA-29vr-ww96-qrqg: without a sandbox no standing allowance covers a command (c11).
Item 10 as written there is `allowanceRunsUnsandboxed`; `no_sandbox_allowance_superseded` proves
the conflict.
-/
import AutoSEModel.Approval.NoSandbox
import AutoSEModel.Tools.Sandbox
import AutoSEModel.Tools.SandboxRun
import AutoSEModel.DR.DR086Py

namespace AutoSE.DR.DR_086

/-- "The workspace read-write. It is the only read-write entry." (DR-086.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Sandbox.write_persists_only_in_workspace

/-- "A later entry covers an earlier one on its own path and below, so what a path is, is decided by the last entry at it or above it" (DR-086.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Sandbox.later_entry_decides

/-- "Secrets hidden, wherever they are and last, so no entry above can show them again" (DR-086.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Sandbox.hidden_stays_hidden

/-- "The home directory replaced by an empty directory in memory." (DR-086.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Sandbox.home_is_a_stand_in

/-- "The shapes the shell check missed have no effect outside the workspace any more where the sandbox runs" (DR-086.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Sandbox.confined_whatever_the_command

/-- "Every command AutoSE runs for the agent runs in a bubblewrap sandbox where one is available." (DR-086.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.SandboxRun.agent_commands_are_boxed

/-- "never from a workspace's `.autose/config.yaml`: the commands being confined can write that file." (DR-086.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.SandboxRun.workspace_file_never_sets_sandbox

/-- "commands run as before, under the shell check alone. The start-up warnings say so once, with the reason." (DR-086.c8) -/
def c8 : Prop := type_of% @AutoSE.Tools.SandboxRun.without_backend_runs_as_before

/-- "`sandbox: {mode: require}` refuses every command instead, saying why" (DR-086.c9) -/
def c9 : Prop := type_of% @AutoSE.Tools.SandboxRun.require_refuses_every_command

/-- "a command is approved, then checked, then run in the sandbox." (DR-086.c10) -/
def c10 : Prop := type_of% @AutoSE.Tools.SandboxRun.approved_then_checked_then_boxed

/-- "Without a sandbox, no standing allowance covers a command: every `run_command` call is put to the person." (DR-086.c11) -/
def c11 : Prop := type_of% @AutoSE.Approval.NoSandbox.every_command_asks

open AutoSE.Approval in
/-- DR-086 item 10 as written, before GHSA-29vr-ww96-qrqg, read where there is no sandbox:
"An allowance still lets a command run without anyone reading it": some `run_command` call in an
attended, unstopped session without `--yes` is answered without the person. -/
def allowanceRunsUnsandboxed : Prop :=
  ∃ (url : Url) (b : Bridge.Bridge) (live : Bridge.Live) (r : AutoSE.Approval.Req), url.sandboxed = false ∧
    r.tool = "run_command" ∧ live.stopped = false ∧ b.yolo = false ∧ live.unattended = false ∧
    Bridge.askDecide url b live r ≠ none

/-- Item 10 as written and its replacement where there is no sandbox (DR-086.c11) cannot both
hold. -/
theorem no_sandbox_allowance_superseded : ¬ (allowanceRunsUnsandboxed ∧ c11) := by
  rintro ⟨⟨url, b, live, r, hs, ht, h1, h2, h3, hn⟩, h11⟩
  exact hn ((h11 url hs).2.2 b live r ht h1 h2 h3)

/-- "Toolchains under it shown again read-only, when they exist" (DR-086.c13) -/
def c13 : Prop := type_of% @toolchains_are_the_listed

/-- "Package caches under it shown with a throwaway layer on top" (DR-086.c14) -/
def c14 : Prop := type_of% @caches_are_the_listed

/-- "Each command gets its own PID, IPC and UTS namespaces, and dies with AutoSE" (DR-086.c15) -/
def c15 : Prop := type_of% @own_namespaces_and_dies_with_autose

/-- "A background command goes without `--die-with-parent`" (DR-086.c16) -/
def c16 : Prop := type_of% @background_outlives

/-- "The network is kept by default" (DR-086.c17) -/
def c17 : Prop := type_of% @network_kept_unless_cut

/-- "`/run` replaced by an empty directory, with `/run/systemd/resolve` shown again read-only so
names resolve." (DR-086.c18) -/
def c18 : Prop := type_of% @run_emptied_resolver_kept

/-- "An install reads what was downloaded before; what it adds is gone when the command ends." (DR-086.c19) -/
def c19 : Prop := type_of% @cache_is_a_throwaway_overlay

/-- "A fresh `/tmp` and `/var/tmp`, a minimal `/dev`, and the sandbox's own `/proc`." (DR-086.c20) -/
def c20 : Prop := type_of% @fresh_tmp_dev_proc

/-- DR-086 decides: every command AutoSE runs for the agent runs in a bubblewrap sandbox where one
is available: the workspace its only read-write entry, the last entry at or above a path deciding
it, secrets hidden last and the home directory an empty stand-in, so the shapes the shell check
misses no longer reach outside the workspace; the setting is never read from a workspace's config;
without a sandbox commands run under the shell check alone, said once at start-up, or are all
refused under `mode: require`; and approval is unchanged (approved, checked, then run), except
that without a sandbox no standing allowance covers a command. -/
def spec : Prop := c6 ∧ (c1 ∧ c2 ∧ c3 ∧ c4) ∧ c5 ∧ c7 ∧ (c8 ∧ c9) ∧ (c10 ∧ c11) ∧ c13 ∧ c14 ∧ c15 ∧ c16 ∧ c17 ∧ c18 ∧ c19 ∧ c20

/-- **DR-086**, the headline. -/
@[dr_claim "DR-086"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.SandboxRun.agent_commands_are_boxed, ⟨@AutoSE.Tools.Sandbox.write_persists_only_in_workspace, @AutoSE.Tools.Sandbox.later_entry_decides, @AutoSE.Tools.Sandbox.hidden_stays_hidden, @AutoSE.Tools.Sandbox.home_is_a_stand_in⟩, @AutoSE.Tools.Sandbox.confined_whatever_the_command, @AutoSE.Tools.SandboxRun.workspace_file_never_sets_sandbox, ⟨@AutoSE.Tools.SandboxRun.without_backend_runs_as_before, @AutoSE.Tools.SandboxRun.require_refuses_every_command⟩, ⟨@AutoSE.Tools.SandboxRun.approved_then_checked_then_boxed, @AutoSE.Approval.NoSandbox.every_command_asks⟩, toolchains_are_the_listed, caches_are_the_listed, own_namespaces_and_dies_with_autose, background_outlives, network_kept_unless_cut, run_emptied_resolver_kept, cache_is_a_throwaway_overlay, fresh_tmp_dev_proc⟩

end AutoSE.DR.DR_086

