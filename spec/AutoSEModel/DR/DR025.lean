/-
DR-025: Read-Only Git Inspection Is a Built-In Tool, Not an Approved Shell Command.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states. The headline follows the DR: the three tools
are read-only and ungated (c1) *because* three properties hold, no shell (c2), no model-supplied
flags (c3, made good by the pathspec amendment c910) and no revisions (c4); the config
amendments keep git from running or reading what the workspace names (c7, c912, c911);
everything else stays with `run_command` (c5); and a folder with no history is answered (c6).

Registered out of scope in `spec/claims/DR-025.toml`, with their reasons:
* DR-025.c8: Wall-clock subprocess timeout against an external process.
-/
import AutoSEModel.Tools.Env
import AutoSEModel.Tools.Git
import AutoSEModel.Tools.GitGuard
import AutoSEModel.Tools.Stages
import AutoSEModel.DR.DR025Py

namespace AutoSE.DR.DR_025

/-- "`git_status`, `git_diff`, and `git_log` are built-in tools in `READ_ONLY_TOOL_NAMES`, available to every stage entitled to observe the workspace, and **not** approval-gated." (DR-025.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Stages.git_tools_read_only_everywhere

/-- "Every invocation is an argv list passed to `subprocess.run` with `shell=False`." (DR-025.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Git.argv_list

/-- "It is resolved through `Workspace` — so it cannot name a file outside the root — and placed after a `--` separator" (DR-025.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Git.pathspec_stays_inside

/-- "None of these handlers accepts a revision or a range." (DR-025.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Git.no_revision

/-- "Anything past those three subcommands stays with `run_command`, where a human reads the exact command first." (DR-025.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Git.only_three_subcommands

/-- "All three handlers return an ordinary informational string" (DR-025.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Git.not_a_repository_is_information

/-- "Environment hardening on every call: `GIT_OPTIONAL_LOCKS=0` so an inspection never blocks on or takes the index lock, `GIT_PAGER=cat` so a repository that configures a forced pager cannot hang a captured pipe, and `GIT_TERMINAL_PROMPT=0` so nothing can block waiting for credentials." (DR-025.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Env.git_hardened_every_call

/-- "Every call passes `--literal-pathspecs`, so git reads the path as a path: `:/x` and `:(top)x`, which would name `x` from the top of the repository, name a file under the workspace like any other. When the workspace is a directory inside a larger repository, or git cannot say where it is, a call without a path is limited to it (`-- .`), so status, diff and log show only the workspace's files." (DR-025.c910) -/
def c910 : Prop := type_of% @AutoSE.Tools.Git.literal_and_scoped

/-- "The git tools run no program a repository's config names: every git call AutoSE makes passes `-c core.fsmonitor= -c core.hooksPath=/dev/null -c diff.external=`, and `diff`, `log` and `show` also pass `--no-ext-diff --no-textconv`; and `write_file` and `edit_file` refuse any path in git's own folder" (DR-025.c912) -/
def c912 : Prop := type_of% @AutoSE.Tools.GitGuard.git_runs_no_configured_program

/-- "The config git reads is an allowlist: AutoSE's own command line, and config files outside the workspace or in git's own folder in it. git runs with `GIT_CONFIG_NOSYSTEM=1`, and `GIT_CONFIG_GLOBAL`, `HOME` and `XDG_CONFIG_HOME` set to the null device, so it reads no system or global file; of those, only `safe.directory` is carried over, on the command line, read from no file in the workspace and with no includes or trace output. Before each call git lists the files it would read, with their includes, and a file in the workspace outside git's own folder refuses the call. Every call passes `-c safe.bareRepository=explicit`, and AutoSE refuses a top folder that has no `.git` but has `HEAD` with `refs` or `commondir`, which covers every layout git opens as a bare repository, on a git too old to know that setting as well. Signature checks are pinned off: `-c log.showSignature=false` and empty `gpg.program`, `gpg.x509.program` and `gpg.ssh.program`; `log` and `show` also pass `--no-show-signature`. No git starts inside a submodule: `-c diff.submodule=short -c status.submoduleSummary=false`, and `status` and `diff` pass `--ignore-submodules=dirty`. The git that runs is the first on `PATH` outside the workspace, and the `PATH` git is given keeps only absolute folders outside it. Every filter driver the config names is switched off (empty `clean`, `smudge` and `process`, `required=false`), since the agent chooses which files use a filter and git runs it in the work tree, where a relative script or `python -m` loads code the agent wrote. A filter whose name holds `=` cannot be switched off that way, so it refuses the call; and git runs with `GIT_NO_LAZY_FETCH=1`, so a partial clone fetches nothing through the remote's programs." (DR-025.c911) -/
def c911 : Prop := type_of% @AutoSE.Tools.GitGuard.git_reads_no_workspace_config

/-- The three properties the DR says make ungated git inspection safe, each with the amendment
that made it hold: no shell, no model-supplied flags (a path stays a path, inside the
workspace), no revisions. -/
def safe : Prop := c2 ∧ (c3 ∧ c910) ∧ c4

/-- What the config amendments add: hardened environment, no program the repository's config
names, and no config read from the workspace. -/
def configSealed : Prop := c7 ∧ c912 ∧ c911

/-- "At a repository's top nothing is added, so its log is unchanged." (DR-025.c12) -/
def c12 : Prop := type_of% @AutoSE.Tools.Git.literal_and_scoped

/-- "`_read_only()` in `workflows/stages.py` now returns `READ_ONLY_TOOL_NAMES` rather than
restating a list" (DR-025.c13) -/
def c13 : Prop := type_of% @read_only_is_the_catalog_list

/-- DR-025 decides: `git_status`, `git_diff` and `git_log` are built-in read-only tools every
observing stage gets without approval, safe because they run no shell, take no flag or
revision from the model and run or read nothing the workspace's config names; anything else
stays with the approved `run_command`, and a folder with no history is an answer. -/
def spec : Prop := (safe ∧ configSealed) ∧ c1 ∧ c5 ∧ c6 ∧ c12 ∧ c13

/-- **DR-025**, the headline. -/
@[dr_claim "DR-025"]
theorem holds : spec :=
  ⟨⟨⟨@AutoSE.Tools.Git.argv_list,
      ⟨@AutoSE.Tools.Git.pathspec_stays_inside, @AutoSE.Tools.Git.literal_and_scoped⟩,
      @AutoSE.Tools.Git.no_revision⟩,
    ⟨@AutoSE.Tools.Env.git_hardened_every_call, @AutoSE.Tools.GitGuard.git_runs_no_configured_program,
      @AutoSE.Tools.GitGuard.git_reads_no_workspace_config⟩⟩,
   @AutoSE.Tools.Stages.git_tools_read_only_everywhere, @AutoSE.Tools.Git.only_three_subcommands,
   @AutoSE.Tools.Git.not_a_repository_is_information, @AutoSE.Tools.Git.literal_and_scoped, read_only_is_the_catalog_list⟩

end AutoSE.DR.DR_025

