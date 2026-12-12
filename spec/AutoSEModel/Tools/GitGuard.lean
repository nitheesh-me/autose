/-
The git tools run no program a repository's config names (DR-025, amended).

`git_status`, `git_diff` and `git_log` run without approval. A repository's `.git/config` names
programs git runs (`core.fsmonitor`, `diff.external`, a textconv driver, hooks), so a config the
agent wrote would run a command nobody approved. Two ends close it: `write_file` and `edit_file`
refuse git's own folder (`Workspace.git_refusal`), and `run_git` switches those programs off on
every call (`_harden`).

Modelled: the argument list `_harden` builds, and the `.git`-part check on the path relative to
the workspace (case is folded in Python; here names are compared as given, and the folder a
`.git` file or link leads to is not modelled).

DR-025.c911 (GHSA-hm4q-8m75-7h35) adds where git's config comes from: the files git reads are
an allowlist, AutoSE's own command line and the repository's own config file, which is in a
`.git` the edit tools refuse or above the workspace. git's own rules (which files it reads under
which variables, and how it finds the repository) are stated here as definitions, from git's
documentation, not proved.
-/
import AutoSEModel.Trace
import AutoSEModel.Tools.Env

namespace AutoSE.Tools.GitGuard

/-- The first three pins of `_NO_PROGRAMS` (DR-025.c910). -/
def programPins : List String :=
  ["-c", "core.fsmonitor=", "-c", "core.hooksPath=/dev/null", "-c", "diff.external="]

/-- The rest (DR-025.c911): no bare repository found by discovery, no signature check, and no
signing program. -/
def discoveryAndSigningPins : List String :=
  ["-c", "safe.bareRepository=explicit", "-c", "log.showSignature=false",
   "-c", "gpg.program=", "-c", "gpg.x509.program=", "-c", "gpg.ssh.program="]

/-- `_NO_PROGRAMS`. -/
def noPrograms : List String := programPins ++ discoveryAndSigningPins

/-- `_DIFFING`. -/
def diffing : List String := ["diff", "log", "show"]

/-- `_SIGNED`. -/
def signed : List String := ["log", "show"]

/-- The switches that follow a diffing subcommand. -/
def switchesFor (s : String) : List String :=
  if s ∈ signed then ["--no-ext-diff", "--no-textconv", "--no-show-signature"]
  else ["--no-ext-diff", "--no-textconv"]

/-- Insert the diff switches right after the first argument that is not an option, when it is a
diffing subcommand. -/
def insertAfterSub : List String → List String
  | [] => []
  | a :: rest =>
    if a.startsWith "-" then a :: insertAfterSub rest
    else if a ∈ diffing then a :: (switchesFor a ++ rest)
    else a :: rest

/-- `_harden`. -/
@[py_mirror "logic.common.repository._harden"]
def harden (args : List String) : List String := noPrograms ++ insertAfterSub args

/-- The subcommand `insertAfterSub` finds: the first argument that is not an option. -/
def subOf : List String → Option String
  | [] => none
  | a :: rest => if a.startsWith "-" then subOf rest else some a

/-- After a diffing subcommand, its switches come next. -/
theorem switches_follow (args : List String) (s : String) (hs : subOf args = some s)
    (hd : s ∈ diffing) :
    ∃ pre post, insertAfterSub args = pre ++ s :: (switchesFor s ++ post) := by
  induction args with
  | nil => simp [subOf] at hs
  | cons a rest ih =>
    by_cases ha : a.startsWith "-" = true
    · simp only [subOf, ha, ↓reduceIte] at hs
      obtain ⟨pre, post, h⟩ := ih hs
      exact ⟨a :: pre, post, by simp [insertAfterSub, ha, h]⟩
    · simp only [subOf, ha, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hs
      subst hs
      exact ⟨[], rest, by simp [insertAfterSub, ha, hd]⟩

/-- After a diffing subcommand, the two switches come next. -/
theorem switches_follow_diffing (args : List String) (s : String) (hs : subOf args = some s)
    (hd : s ∈ diffing) :
    ∃ pre post, insertAfterSub args = pre ++ s :: "--no-ext-diff" :: "--no-textconv" :: post := by
  obtain ⟨pre, post, h⟩ := switches_follow args s hs hd
  unfold switchesFor at h
  split at h
  · exact ⟨pre, "--no-show-signature" :: post, by simpa using h⟩
  · exact ⟨pre, post, by simpa using h⟩

/-- `Workspace.git_refusal`'s part check: a path (as its parts under the workspace) with a `.git`
part is refused. -/
@[py_mirror "logic.common.workspace.Workspace.git_refusal"]
def gitRefused (parts : List String) : Bool := parts.any (· == ".git")

/-- **DR-025.c910.** Every git call AutoSE makes starts by switching off `core.fsmonitor`, hooks
and `diff.external`, a diffing subcommand also gets `--no-ext-diff --no-textconv`, and the edit
tools refuse any path with a `.git` part: `.git/config`, `.git/hooks/…`, a nested repository's. -/
@[dr_claim "DR-025.c910"]
theorem git_runs_no_configured_program :
    (∀ args, (harden args).take 6 = programPins) ∧
    (∀ args s, subOf args = some s → s ∈ diffing →
      ∃ pre post, harden args = noPrograms ++ pre ++ s :: "--no-ext-diff" :: "--no-textconv" :: post) ∧
    (∀ pre post : List String, gitRefused (pre ++ ".git" :: post) = true) := by
  refine ⟨fun args => ?_, fun args s hs hd => ?_, fun pre post => ?_⟩
  · simp [harden, noPrograms, programPins]
  · obtain ⟨pre, post, h⟩ := switches_follow_diffing args s hs hd
    exact ⟨pre, post, by simp [harden, h]⟩
  · simp [gitRefused]

/-- The cases `tests/test_git_config_guard.py::test_harden_matches_the_model` checks. -/
theorem harden_examples :
    harden ["status", "--porcelain"] = noPrograms ++ ["status", "--porcelain"] ∧
    harden ["--literal-pathspecs", "diff", "--", "."] =
      noPrograms ++ ["--literal-pathspecs", "diff", "--no-ext-diff", "--no-textconv", "--", "."] ∧
    harden ["--literal-pathspecs", "log", "-n", "5"] =
      noPrograms ++ ["--literal-pathspecs", "log", "--no-ext-diff", "--no-textconv",
        "--no-show-signature", "-n", "5"] ∧
    harden ["rev-parse", "--show-prefix"] = noPrograms ++ ["rev-parse", "--show-prefix"] := by
  decide +kernel

/-- `git_folder_refused`: the paths the test writes to. -/
theorem git_folder_refused :
    gitRefused [".git", "config"] = true ∧ gitRefused ["sub", ".git", "config"] = true ∧
    gitRefused [".git", "hooks", "pre-commit"] = true ∧ gitRefused ["notes", ".gitignore"] = false := by
  decide

/-! ## Where git's config comes from (DR-025.c911) -/

/-- Where discovery from the workspace's top folder finds the repository. -/
inductive Found where
  /-- A `.git` at the top folder: `config` is in git's own folder, which the edit tools refuse. -/
  | dotGit
  /-- The top folder itself, as a bare repository: its `config` is a file the edit tools write. -/
  | top
  /-- A folder above the workspace, which the edit tools cannot reach. -/
  | above
  deriving DecidableEq, Repr

/-- A config file git reads, or AutoSE's own command line. -/
inductive Source where
  | system
  | global
  /-- The config file of the repository discovery found. -/
  | repository (found : Found)
  | commandLine
  deriving DecidableEq, Repr

/-- git's rule for which config files it reads (git-config(1), FILES and ENVIRONMENT):
`GIT_CONFIG_NOSYSTEM` drops the system file, and `GIT_CONFIG_GLOBAL` names the one global file,
here the null device, which holds nothing. -/
def configSources (env : Env.Env) (found : Found) : List Source :=
  (if Env.get env "GIT_CONFIG_NOSYSTEM" = some "1" then [] else [Source.system]) ++
  (if Env.get env "GIT_CONFIG_GLOBAL" = some "/dev/null" then [] else [Source.global]) ++
  [Source.repository found, Source.commandLine]

/-- git's discovery at the workspace's top folder (`setup_git_directory_gently`): a `.git` there
first; else the folder itself when it is laid out as a bare repository, unless
`safe.bareRepository=explicit` was given, when git stops (`none`); else the folders above. -/
def discover (hasDotGit laidOutBare : Bool) (args : List String) : Option Found :=
  if hasDotGit then some .dotGit
  else if laidOutBare then
    (if "safe.bareRepository=explicit" ∈ args then none else some .top)
  else some .above

/-- `_BARE_LAYOUT`. -/
def bareLayout : List String := ["HEAD", "objects", "refs"]

/-- `_bare_at`: the top folder (its entries) has no `.git` and has all of `HEAD`, `objects` and
`refs`. -/
@[py_mirror "logic.common.repository._bare_at"]
def bareAt (entries : List String) : Bool :=
  !(entries.contains ".git") && bareLayout.all (entries.contains ·)

/-- What git is laid out to find at the top folder, from its entries: git's own test is
narrower than `bareAt` (it also checks what `HEAD` holds), so any folder git takes as bare is one
`bareAt` refuses. -/
def gitTakesBare (entries : List String) (headValid : Bool) : Bool := bareAt entries && headValid

/-- `run_git`: the config sources of a call, or `none` when no git runs or git stops. AutoSE's
own check comes first, then git with `_harden`'s arguments and `gitEnv`'s environment. -/
@[py_mirror "logic.common.repository.run_git"]
def runGitSources (entries : List String) (headValid : Bool) (upper : String → String)
    (env : Env.Env) (args : List String) : Option (List Source) :=
  if bareAt entries then none
  else (discover (entries.contains ".git") (gitTakesBare entries headValid) (harden args)).map
    (configSources (Env.gitEnv upper env))

/-- `_CARRIED`. -/
def carried : List String := ["safe.directory"]

/-- `_read_carried`: from `git config --show-scope` lines (scope, value) for a carried name,
`name=value` for those in the system and global scopes. -/
@[py_mirror "logic.common.repository._read_carried"]
def readCarried (name : String) (lines : List (String × String)) : List String :=
  (lines.filter (fun l => l.1 == "system" || l.1 == "global")).map (fun l => name ++ "=" ++ l.2)

/-- `safe.bareRepository=explicit` alone keeps git from opening the top folder: a git that
honours it never finds `.top`. -/
theorem explicit_never_top (hasDotGit laidOutBare : Bool) (args : List String) :
    discover hasDotGit laidOutBare (harden args) ≠ some .top := by
  have h : "safe.bareRepository=explicit" ∈ harden args := by
    simp [harden, noPrograms, discoveryAndSigningPins]
  unfold discover
  cases hasDotGit <;> cases laidOutBare <;> simp [h]

/-- **DR-025.c911.** The config a git call reads is an allowlist: AutoSE's own command line and
the config file of a repository whose git folder the edit tools refuse (`.git`) or cannot reach
(above the workspace); never the system file, the global file (in the workspace when the
workspace holds the home directory), or a bare repository laid out at the workspace's top.
Signature checks are pinned off, every signing program is pinned empty, `log` and `show` get
`--no-show-signature`, and only `safe.directory` is carried over from the person's own config. -/
@[dr_claim "DR-025.c911"]
theorem git_reads_no_workspace_config :
    (∀ entries headValid upper env args srcs,
      runGitSources entries headValid upper env args = some srcs →
      ∀ s ∈ srcs, s = Source.commandLine ∨ s = Source.repository .dotGit ∨
        s = Source.repository .above) ∧
    (∀ args, (harden args).take noPrograms.length = noPrograms) ∧
    ["safe.bareRepository=explicit", "log.showSignature=false", "gpg.program=",
      "gpg.x509.program=", "gpg.ssh.program="].all (noPrograms.contains ·) = true ∧
    (∀ args s, subOf args = some s → s ∈ signed →
      ∃ pre post, harden args = noPrograms ++ pre ++ s ::
        "--no-ext-diff" :: "--no-textconv" :: "--no-show-signature" :: post) ∧
    (∀ name lines, name ∈ carried → ∀ v ∈ readCarried name lines,
      ∃ value, v = "safe.directory" ++ "=" ++ value) := by
  refine ⟨?_, fun args => ?_, by decide, fun args s hs hd => ?_, fun name lines hn v hv => ?_⟩
  · intro entries headValid upper env args srcs h s hs
    unfold runGitSources at h
    split at h
    · cases h
    · obtain ⟨f, hf, rfl⟩ := Option.map_eq_some_iff.mp h
      have hft : f ≠ .top := fun e => explicit_never_top _ _ args (e ▸ hf)
      obtain ⟨hno, hgl⟩ := Env.git_env_no_outside_config upper env
      simp only [configSources, hno, hgl, ↓reduceIte, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl
      · cases f with
        | dotGit => exact Or.inr (Or.inl rfl)
        | top => exact absurd rfl hft
        | above => exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl
  · simp [harden]
  · have hd' : s ∈ diffing := by
      simp only [signed, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl <;> decide
    obtain ⟨pre, post, h⟩ := switches_follow args s hs hd'
    have hsw : switchesFor s = ["--no-ext-diff", "--no-textconv", "--no-show-signature"] := by
      simp [switchesFor, hd]
    exact ⟨pre, post, by simp [harden, h, hsw]⟩
  · simp only [carried, List.mem_cons, List.not_mem_nil, or_false] at hn
    subst hn
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨l.2, rfl⟩

end AutoSE.Tools.GitGuard
