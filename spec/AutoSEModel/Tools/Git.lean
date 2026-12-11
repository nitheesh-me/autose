/-
The read-only git handlers (`src/logic/common/tools/git.py`) and the argv `run_git` builds
(`src/logic/common/repository.py`), DR-025.

The path argument is abstracted to what `Workspace.resolve` and `Workspace.display` make of it:
empty, refused as an escape, or a workspace-relative display string. `run_git`'s answer is an
oracle `(ok, output)`.
-/
import AutoSEModel.Tools.Stages
import AutoSEModel.Tools.FailedWrite

namespace AutoSE.Tools.Git

inductive PathArg where
  | empty
  | escape
  /-- Resolved inside the workspace; `workspace.display(resolved)`. -/
  | inside (shown : String)
  deriving DecidableEq, Repr

/-- `_pathspec`. -/
@[py_mirror "logic.common.tools.git._pathspec"]
def pathspec : PathArg → Except String (List String)
  | .empty => .ok []
  | .escape => .error "Error: path escapes the workspace root; use a path relative to the workspace."
  | .inside s => .ok ["--", s]

/-- The argv `run_git` hands to `subprocess.run` (`shell` is not passed, so it is `False`). -/
@[py_mirror "logic.common.repository.run_git" "logic.common.tools.git._git"]
def argv (args : List String) : List String := ["git", "--no-pager"] ++ args

def statusArgs : List String := ["status", "--porcelain=v1", "--branch"]

def diffArgs (staged : Bool) (p : PathArg) : Except String (List String) :=
  (pathspec p).map fun ps => ["diff"] ++ (if staged then ["--staged"] else []) ++ ps

/-- `max(1, min(count, GIT_LOG_MAX_COUNT))`. -/
def logCount (n : Int) : Nat := (max 1 (min n 100)).toNat

def prettyFormat : String := "--pretty=format:%h  %ad  %an  %s"

def logArgs (n : Int) (p : PathArg) : Except String (List String) :=
  (pathspec p).map fun ps =>
    ["log", "--max-count=" ++ toString (logCount n), "--date=short", prettyFormat] ++ ps

/-- Every git invocation a model can cause: `git_status`, `git_diff(path, staged)` and
`git_log(max_count, path)`; `max_count` already through `int()`. -/
inductive Request where
  | status
  | diff (staged : Bool) (p : PathArg)
  | log (n : Int) (p : PathArg)
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.git.git_status" "logic.common.tools.git.git_diff"
  "logic.common.tools.git.git_log"]
def request : Request → Except String (List String)
  | .status => .ok (argv statusArgs)
  | .diff s p => (diffArgs s p).map argv
  | .log n p => (logArgs n p).map argv

/-! ## Not-a-repository -/

def notRepository : String :=
  "Not a git repository: this workspace has no git history to inspect. " ++
    "Answer from the files themselves."

/-- `_git`'s translation of `run_git`'s answer; `lower` is `str.lower`. -/
def translate (lower : String → String) (ok : Bool) (output : String) : Bool × String :=
  if ok then (true, output)
  else if Edit.isInfix "not a git repository".toList (lower output).toList then
    (false, notRepository)
  else if output.startsWith "Error:" then (false, output)
  else (false, "Error: git failed: " ++ (if output.isEmpty then "no detail" else output))

/-- What each handler returns when `_git` reports failure: its output, unchanged. -/
def handlerResult (r : Bool × String) (onSuccess : String → String) : String :=
  if r.1 then onSuccess r.2 else r.2

/-! ## How git reads a pathspec

Not AutoSE's code: how `git` reads a pathspec after `--`, run with `cwd` the workspace root,
which sits at `wsPrefix` inside the repository. The `:/` and `:(top)` magic name a path from the
top of the repository; anything else is relative to `cwd`. -/
def gitTarget (wsPrefix : String) (spec : String) : List Char :=
  if ":/".toList.isPrefixOf spec.toList then spec.toList.drop 2
  else if ":(top)".toList.isPrefixOf spec.toList then spec.toList.drop 6
  else (wsPrefix ++ "/" ++ spec).toList

/-! ## Claims -/

def fixedOption (a : String) : Prop :=
  a ∈ ["status", "--porcelain=v1", "--branch", "diff", "--staged", "log", "--date=short",
       prettyFormat] ∨ ∃ k, 1 ≤ k ∧ k ≤ 100 ∧ a = "--max-count=" ++ toString k

theorem logCount_bounds (n : Int) : 1 ≤ logCount n ∧ logCount n ≤ 100 := by
  unfold logCount; omega

/-- DR-025: every invocation is a fixed argv list starting with the `git` program. -/
@[dr_claim "DR-025.c2"]
theorem argv_list (r : Request) (a : List String) (h : request r = .ok a) :
    ∃ rest, a = "git" :: "--no-pager" :: rest := by
  cases r with
  | status => cases h; exact ⟨_, rfl⟩
  | diff s p =>
    simp only [request, diffArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; exact ⟨_, rfl⟩)
  | log n p =>
    simp only [request, logArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; exact ⟨_, rfl⟩)

/-- DR-025 says the path cannot name a file outside the workspace root. `Workspace.resolve`
accepts `:/secret.txt` (it is the relative path `:` / `secret.txt`) and `_pathspec` passes it
after `--`, where git reads `:/` as "from the top of the repository": in a workspace that is the
`ws` directory of a larger repository, `git_diff(":/secret.txt")` shows `secret.txt`, outside
the workspace. -/
@[dr_refutes "DR-025.c3" "GHSA-mxxf-jqv8-5x32"]
theorem pathspec_magic_escapes :
    request (.diff false (.inside ":/secret.txt")) =
        .ok ["git", "--no-pager", "diff", "--", ":/secret.txt"] ∧
      gitTarget "ws" ":/secret.txt" = "secret.txt".toList ∧
      "ws/".toList.isPrefixOf (gitTarget "ws" ":/secret.txt") = false := by
  refine ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- DR-025: no handler takes a revision or a range: everything before `--` is a fixed word or a
clamped count, and after it there is at most the one path. -/
@[dr_claim "DR-025.c4"]
theorem no_revision (r : Request) (a : List String) (h : request r = .ok a) :
    ∃ pre post, a = "git" :: "--no-pager" :: (pre ++ post) ∧ (∀ x ∈ pre, fixedOption x) ∧
      (post = [] ∨ ∃ s, post = ["--", s]) := by
  have hc := fun n => logCount_bounds n
  cases r with
  | status =>
    cases h
    refine ⟨statusArgs, [], by simp [argv], ?_, Or.inl rfl⟩
    intro x hx; left; simp [statusArgs] at hx; rcases hx with rfl | rfl | rfl <;> simp
  | diff s p =>
    simp only [request, diffArgs] at h
    cases p with
    | escape => simp [pathspec, Except.map] at h
    | empty =>
      simp [pathspec, Except.map] at h; subst h
      refine ⟨["diff"] ++ (if s then ["--staged"] else []), [], by simp [argv], ?_, Or.inl rfl⟩
      intro x hx; left; cases s <;> simp at hx <;> (try rcases hx with rfl | rfl) <;> simp_all
    | inside t =>
      simp [pathspec, Except.map] at h; subst h
      refine ⟨["diff"] ++ (if s then ["--staged"] else []), ["--", t], by simp [argv], ?_,
        Or.inr ⟨t, rfl⟩⟩
      intro x hx; left; cases s <;> simp at hx <;> (try rcases hx with rfl | rfl) <;> simp_all
  | log n p =>
    simp only [request, logArgs] at h
    have hpre : ∀ x ∈ ["log", "--max-count=" ++ toString (logCount n), "--date=short",
        prettyFormat], fixedOption x := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl
      · left; simp
      · right; exact ⟨logCount n, (hc n).1, (hc n).2, rfl⟩
      · left; simp
      · left; simp
    cases p with
    | escape => simp [pathspec, Except.map] at h
    | empty =>
      simp [pathspec, Except.map] at h; subst h
      exact ⟨_, [], by simp [argv], hpre, Or.inl rfl⟩
    | inside t =>
      simp [pathspec, Except.map] at h; subst h
      exact ⟨_, ["--", t], by simp [argv], hpre, Or.inr ⟨t, rfl⟩⟩

/-- DR-025: the only subcommands the handlers run are `status`, `diff` and `log`; any other git
command goes through `run_command`, which needs approval. -/
@[dr_claim "DR-025.c5"]
theorem only_three_subcommands (r : Request) (a : List String) (h : request r = .ok a) :
    a[2]? ∈ [some "status", some "diff", some "log"] ∧
      "run_command" ∈ Stages.approvalRequired := by
  refine ⟨?_, by decide⟩
  cases r with
  | status => cases h; simp [argv, statusArgs]
  | diff s p =>
    simp only [request, diffArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; simp [argv])
  | log n p =>
    simp only [request, logArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; simp [argv])

/-- DR-025: in a workspace that is not a repository every handler answers with the same
informational text, which the agent loop does not count as an error. -/
@[dr_claim "DR-025.c6"]
theorem not_a_repository_is_information (lower : String → String) (output : String)
    (h : Edit.isInfix "not a git repository".toList (lower output).toList = true)
    (onSuccess : String → String) :
    handlerResult (translate lower false output) onSuccess = notRepository ∧
      FailedWrite.isErrorResult notRepository = false := by
  refine ⟨?_, by decide⟩
  simp only [handlerResult, translate, h, if_true, Bool.false_eq_true, if_false]

end AutoSE.Tools.Git
