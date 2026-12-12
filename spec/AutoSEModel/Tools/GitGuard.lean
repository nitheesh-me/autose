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
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.GitGuard

/-- `_NO_PROGRAMS`. -/
def noPrograms : List String :=
  ["-c", "core.fsmonitor=", "-c", "core.hooksPath=/dev/null", "-c", "diff.external="]

/-- `_DIFFING`. -/
def diffing : List String := ["diff", "log", "show"]

/-- Insert the diff switches right after the first argument that is not an option, when it is a
diffing subcommand. -/
def insertAfterSub : List String → List String
  | [] => []
  | a :: rest =>
    if a.startsWith "-" then a :: insertAfterSub rest
    else if a ∈ diffing then a :: "--no-ext-diff" :: "--no-textconv" :: rest
    else a :: rest

/-- `_harden`. -/
@[py_mirror "logic.common.repository._harden"]
def harden (args : List String) : List String := noPrograms ++ insertAfterSub args

/-- The subcommand `insertAfterSub` finds: the first argument that is not an option. -/
def subOf : List String → Option String
  | [] => none
  | a :: rest => if a.startsWith "-" then subOf rest else some a

/-- After a diffing subcommand, the two switches come next. -/
theorem switches_follow_diffing (args : List String) (s : String) (hs : subOf args = some s)
    (hd : s ∈ diffing) :
    ∃ pre post, insertAfterSub args = pre ++ s :: "--no-ext-diff" :: "--no-textconv" :: post := by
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

/-- `Workspace.git_refusal`'s part check: a path (as its parts under the workspace) with a `.git`
part is refused. -/
@[py_mirror "logic.common.workspace.Workspace.git_refusal"]
def gitRefused (parts : List String) : Bool := parts.any (· == ".git")

/-- **DR-025.c910.** Every git call AutoSE makes starts by switching off `core.fsmonitor`, hooks
and `diff.external`, a diffing subcommand also gets `--no-ext-diff --no-textconv`, and the edit
tools refuse any path with a `.git` part: `.git/config`, `.git/hooks/…`, a nested repository's. -/
@[dr_claim "DR-025.c910"]
theorem git_runs_no_configured_program :
    (∀ args, (harden args).take 6 = noPrograms) ∧
    (∀ args s, subOf args = some s → s ∈ diffing →
      ∃ pre post, harden args = noPrograms ++ pre ++ s :: "--no-ext-diff" :: "--no-textconv" :: post) ∧
    (∀ pre post : List String, gitRefused (pre ++ ".git" :: post) = true) := by
  refine ⟨fun args => ?_, fun args s hs hd => ?_, fun pre post => ?_⟩
  · simp [harden, noPrograms]
  · obtain ⟨pre, post, h⟩ := switches_follow_diffing args s hs hd
    exact ⟨pre, post, by simp [harden, h]⟩
  · simp [gitRefused]

/-- The cases `tests/test_git_config_guard.py::test_harden_matches_the_model` checks. -/
theorem harden_examples :
    harden ["status", "--porcelain"] = noPrograms ++ ["status", "--porcelain"] ∧
    harden ["--literal-pathspecs", "diff", "--", "."] =
      noPrograms ++ ["--literal-pathspecs", "diff", "--no-ext-diff", "--no-textconv", "--", "."] ∧
    harden ["--literal-pathspecs", "log", "-n", "5"] =
      noPrograms ++ ["--literal-pathspecs", "log", "--no-ext-diff", "--no-textconv", "-n", "5"] ∧
    harden ["rev-parse", "--show-prefix"] = noPrograms ++ ["rev-parse", "--show-prefix"] := by
  decide +kernel

/-- `git_folder_refused`: the paths the test writes to. -/
theorem git_folder_refused :
    gitRefused [".git", "config"] = true ∧ gitRefused ["sub", ".git", "config"] = true ∧
    gitRefused [".git", "hooks", "pre-commit"] = true ∧ gitRefused ["notes", ".gitignore"] = false := by
  decide

end AutoSE.Tools.GitGuard
