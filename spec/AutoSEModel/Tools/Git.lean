/-
The read-only git handlers (`src/logic/common/tools/git.py`) and the argv `run_git` builds
(`src/logic/common/repository.py`), DR-025.

The path argument is abstracted to what `Workspace.resolve` and `Workspace.display` make of it:
empty, refused as an escape, or a workspace-relative display string. `run_git`'s answer is an
oracle `(ok, output)`, and so is whether a path-less call is limited to the workspace (`sub`:
`git rev-parse --show-prefix` printed a prefix, or failed).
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

def escapeError : String :=
  "Error: path escapes the workspace root; use a path relative to the workspace."

/-- `_scope`: `-- .` unless git said the workspace is a repository's top. -/
@[py_mirror "logic.common.tools.git._scope"]
def scope (sub : Bool) : List String := if sub then ["--", "."] else []

/-- `_pathspec`. -/
@[py_mirror "logic.common.tools.git._pathspec"]
def pathspec (sub : Bool) : PathArg → Except String (List String)
  | .empty => .ok (scope sub)
  | .escape => .error escapeError
  | .inside s => .ok ["--", s]

/-- The argv `run_git` hands to `subprocess.run` (`shell` is not passed, so it is `False`), for
the arguments `_git` passes it: `--literal-pathspecs` first. -/
@[py_mirror "logic.common.repository.run_git" "logic.common.tools.git._git"]
def argv (args : List String) : List String := ["git", "--no-pager", "--literal-pathspecs"] ++ args

def statusArgs (sub : Bool) : List String := ["status", "--porcelain=v1", "--branch"] ++ scope sub

def diffArgs (sub staged : Bool) (p : PathArg) : Except String (List String) :=
  (pathspec sub p).map fun ps => ["diff"] ++ (if staged then ["--staged"] else []) ++ ps

/-- `max(1, min(count, GIT_LOG_MAX_COUNT))`. -/
def logCount (n : Int) : Nat := (max 1 (min n 100)).toNat

def prettyFormat : String := "--pretty=format:%h  %ad  %an  %s"

def logArgs (sub : Bool) (n : Int) (p : PathArg) : Except String (List String) :=
  (pathspec sub p).map fun ps =>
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
def request (sub : Bool) : Request → Except String (List String)
  | .status => .ok (argv (statusArgs sub))
  | .diff s p => (diffArgs sub s p).map argv
  | .log n p => (logArgs sub n p).map argv

/-- The argv before GHSA-mxxf-jqv8-5x32: no `--literal-pathspecs`, and no path meant no pathspec,
even in a workspace inside a larger repository. -/
def requestBefore : Request → Except String (List String)
  | .status => .ok (["git", "--no-pager"] ++ ["status", "--porcelain=v1", "--branch"])
  | .diff s p => (pathspec false p).map fun ps =>
      ["git", "--no-pager", "diff"] ++ (if s then ["--staged"] else []) ++ ps
  | .log n p => (pathspec false p).map fun ps =>
      ["git", "--no-pager", "log", "--max-count=" ++ toString (logCount n), "--date=short",
        prettyFormat] ++ ps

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

/-- How `git --literal-pathspecs` reads a pathspec after `--`: as a path relative to `cwd`, magic
or not. -/
def gitTargetLiteral (wsPrefix : String) (spec : String) : List Char :=
  (wsPrefix ++ "/" ++ spec).toList

/-- What git reads a pathspec as, given the argv: literally when `--literal-pathspecs` is there. -/
def gitReads (a : List String) (wsPrefix spec : String) : List Char :=
  if "--literal-pathspecs" ∈ a then gitTargetLiteral wsPrefix spec else gitTarget wsPrefix spec

/-! ## Claims -/

/-- Normalise path parts as the OS does (`""` and `.` dropped, `..` goes up); `none` once `..`
goes above the first part. `acc` is reversed. -/
def normParts : List (List Char) → List (List Char) → Option (List (List Char))
  | acc, [] => some acc.reverse
  | acc, p :: ps =>
    if p = [] ∨ p = ['.'] then normParts acc ps
    else if p = ['.', '.'] then
      match acc with
      | [] => none
      | _ :: a => normParts a ps
    else normParts (p :: acc) ps

/-- Whether the path `ws` followed by the parts `ps` stays under `ws` once normalised. -/
def underWs (ps : List (List Char)) : Bool :=
  match normParts [['w', 's']] ps with
  | some (w :: _) => w == ['w', 's']
  | _ => false

theorem normParts_keeps_bottom (ps : List (List Char)) (h : ∀ p ∈ ps, p ≠ ['.', '.']) :
    ∀ acc : List (List Char), ∃ l, normParts acc ps = some (acc.reverse ++ l) := by
  induction ps with
  | nil => intro acc; exact ⟨[], by simp [normParts]⟩
  | cons p ps ih =>
    intro acc
    have hp : p ≠ ['.', '.'] := h p (by simp)
    have hps : ∀ q ∈ ps, q ≠ ['.', '.'] := fun q hq => h q (by simp [hq])
    by_cases hd : p = [] ∨ p = ['.']
    · obtain ⟨l, hl⟩ := ih hps acc
      exact ⟨l, by simp [normParts, hd, hl]⟩
    · obtain ⟨l, hl⟩ := ih hps (p :: acc)
      refine ⟨p :: l, ?_⟩
      simp [normParts, hd, hp, hl]

/-- A path with no `..` part stays under `ws`: git reads `ws/` + it, whose parts are `ws` and its
own. -/
theorem shown_path_stays_under_ws (ps : List (List Char)) (h : ¬ (ps.contains ['.', '.'] = true)) :
    underWs ps = true := by
  have hall : ∀ p ∈ ps, p ≠ ['.', '.'] := by
    intro p hp heq; subst heq; exact h (by simpa using hp)
  obtain ⟨l, hl⟩ := normParts_keeps_bottom ps hall [['w', 's']]
  simp [underWs, hl]

/-- What `Workspace.display` gives for a path `Workspace.resolve` accepted: relative, with no `..`
part. -/
def insideShown (s : String) : Bool :=
  s.toList.head? ≠ some '/' && !((s.toList.splitOn '/').contains ['.', '.'])

def fixedOption (a : String) : Prop :=
  a ∈ ["--literal-pathspecs", "status", "--porcelain=v1", "--branch", "diff", "--staged", "log",
       "--date=short", prettyFormat] ∨ ∃ k, 1 ≤ k ∧ k ≤ 100 ∧ a = "--max-count=" ++ toString k

theorem logCount_bounds (n : Int) : 1 ≤ logCount n ∧ logCount n ≤ 100 := by
  unfold logCount; omega

/-- DR-025: every invocation is a fixed argv list starting with the `git` program. -/
@[dr_claim "DR-025.c2"]
theorem argv_list (sub : Bool) (r : Request) (a : List String) (h : request sub r = .ok a) :
    ∃ rest, a = "git" :: "--no-pager" :: rest := by
  cases r with
  | status => cases h; exact ⟨_, rfl⟩
  | diff s p =>
    simp only [request, diffArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; exact ⟨_, rfl⟩)
  | log n p =>
    simp only [request, logArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; exact ⟨_, rfl⟩)

/-- Before GHSA-mxxf-jqv8-5x32, kept as the record of the finding. DR-025 says the path cannot
name a file outside the workspace root. `Workspace.resolve` accepts `:/secret.txt` (it is the
relative path `:` / `secret.txt`) and `_pathspec` passed it after `--`, where git reads `:/` as
"from the top of the repository": in a workspace that is the `ws` directory of a larger
repository, `git_diff(":/secret.txt")` showed `secret.txt`, outside the workspace. -/
theorem pathspec_magic_escapes_before :
    requestBefore (.diff false (.inside ":/secret.txt")) =
        .ok ["git", "--no-pager", "diff", "--", ":/secret.txt"] ∧
      gitReads ["git", "--no-pager", "diff", "--", ":/secret.txt"] "ws" ":/secret.txt" =
        "secret.txt".toList ∧
      "ws/".toList.isPrefixOf (gitTarget "ws" ":/secret.txt") = false := by
  refine ⟨rfl, by decide +kernel, by decide +kernel⟩

/-- Every argv a handler builds has `--literal-pathspecs` before its subcommand. -/
theorem literal_always (sub : Bool) (r : Request) (a : List String) (h : request sub r = .ok a) :
    a.take 3 = ["git", "--no-pager", "--literal-pathspecs"] := by
  cases r with
  | status => cases h; rfl
  | diff s p =>
    simp only [request, diffArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; rfl)
  | log n p =>
    simp only [request, logArgs] at h
    cases p <;> simp [pathspec, Except.map] at h <;> (subst h; rfl)

/-- DR-025: "It is resolved through `Workspace` — so it cannot name a file outside the root — and
placed after a `--` separator". Whatever the request, what follows `--` is the path as
`Workspace` resolved and displayed it, or `.` (the workspace itself, when no path was given in a
workspace inside a larger repository); the argv has `--literal-pathspecs`, so git reads it as the
path `ws/` + that text, pathspec magic or not. It stays under `ws` because what `Workspace`
displays for a resolved path inside the root has no `..` part and does not start with `/`
(`Workspace.resolve` is not modelled here: the second conjunct takes `insideShown` of every path a
request holds as its premise, and concludes that what follows `--` stays under `ws` once
normalised, `underWs`, which `../secret.txt` would not).
With the advisory's `:/secret.txt` and `:(top)secret.txt`. -/
@[dr_claim "DR-025.c3"]
theorem pathspec_stays_inside :
    (∀ (sub : Bool) (r : Request) (a : List String), request sub r = .ok a →
      "--literal-pathspecs" ∈ a ∧
      ∀ (pre : List String) (s : String), a = pre ++ ["--", s] →
        (s = "." ∨ ∃ st p, (r = .diff st (.inside p) ∨ ∃ n, r = .log n (.inside p)) ∧ s = p) ∧
        gitReads a "ws" s = ("ws/" ++ s).toList) ∧
    (∀ (sub : Bool) (r : Request) (a : List String), request sub r = .ok a →
      (∀ st p n, (r = .diff st (.inside p) ∨ r = .log n (.inside p)) → insideShown p = true) →
      ∀ (pre : List String) (s : String), a = pre ++ ["--", s] →
        gitReads a "ws" s = ("ws/" ++ s).toList ∧ (s = "." ∨ insideShown s = true) ∧
        underWs (s.toList.splitOn '/') = true) ∧
    underWs ("../secret.txt".toList.splitOn '/') = false ∧
    request false (.diff false (.inside ":/secret.txt")) =
      .ok ["git", "--no-pager", "--literal-pathspecs", "diff", "--", ":/secret.txt"] ∧
    gitReads ["git", "--no-pager", "--literal-pathspecs", "diff", "--", ":/secret.txt"] "ws"
      ":/secret.txt" = "ws/:/secret.txt".toList ∧
    gitReads ["git", "--no-pager", "--literal-pathspecs", "log", "--", ":(top)secret.txt"] "ws"
      ":(top)secret.txt" = "ws/:(top)secret.txt".toList ∧
    request true .status =
      .ok ["git", "--no-pager", "--literal-pathspecs", "status", "--porcelain=v1", "--branch", "--",
        "."] ∧
    request false .status =
      .ok ["git", "--no-pager", "--literal-pathspecs", "status", "--porcelain=v1", "--branch"] ∧
    insideShown ":/secret.txt" = true ∧ insideShown "secret.txt" = true ∧
    insideShown "../secret.txt" = false ∧ insideShown "/etc/hostname" = false := by
  suffices hmain : ∀ (sub : Bool) (r : Request) (a : List String), request sub r = .ok a →
      "--literal-pathspecs" ∈ a ∧
      ∀ (pre : List String) (s : String), a = pre ++ ["--", s] →
        (s = "." ∨ ∃ st p, (r = .diff st (.inside p) ∨ ∃ n, r = .log n (.inside p)) ∧ s = p) ∧
        gitReads a "ws" s = ("ws/" ++ s).toList by
    refine ⟨hmain, ?_, by decide +kernel, rfl, by decide +kernel, by decide +kernel, rfl, rfl,
      by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
    intro sub r a h hshown pre s hs
    obtain ⟨_, hrest⟩ := hmain sub r a h
    obtain ⟨hwhich, hreads⟩ := hrest pre s hs
    have hin : s = "." ∨ insideShown s = true := by
      rcases hwhich with hdot | ⟨st, p, hr, rfl⟩
      · exact Or.inl hdot
      · right
        rcases hr with hr | ⟨n, hr⟩
        · exact hshown st s 0 (Or.inl hr)
        · exact hshown false s n (Or.inr hr)
    refine ⟨hreads, hin, ?_⟩
    apply shown_path_stays_under_ws
    rcases hin with rfl | hin
    · decide
    · simp only [insideShown, Bool.and_eq_true, Bool.not_eq_true'] at hin
      rw [hin.2]; simp
  intro sub r a h
  have hlit : "--literal-pathspecs" ∈ a := by
    have ht := literal_always sub r a h
    have : "--literal-pathspecs" ∈ a.take 3 := by rw [ht]; simp
    exact List.mem_of_mem_take this
  refine ⟨hlit, ?_⟩
  intro pre s hs
  refine ⟨?_, by simp [gitReads, hlit, gitTargetLiteral]⟩
  have h2 : a.getLast? = some s ∧ a.dropLast.getLast? = some "--" := by subst hs; simp
  cases r with
  | status =>
    cases sub <;> simp [request, argv, statusArgs, scope] at h <;> subst h <;> simp at h2
    exact Or.inl h2.symm
  | diff st p =>
    cases p with
    | escape => simp [request, diffArgs, pathspec, Except.map] at h
    | empty =>
      cases sub <;> cases st <;> simp [request, diffArgs, pathspec, scope, argv, Except.map] at h <;>
        subst h <;> simp at h2 <;> exact Or.inl h2.symm
    | inside t =>
      cases st <;> simp [request, diffArgs, pathspec, argv, Except.map] at h <;> subst h <;>
        simp at h2 <;> exact Or.inr ⟨_, t, Or.inl rfl, h2.symm⟩
  | log n p =>
    cases p with
    | escape => simp [request, logArgs, pathspec, Except.map] at h
    | empty =>
      cases sub <;> simp [request, logArgs, pathspec, scope, argv, Except.map] at h <;>
        subst h <;> simp [prettyFormat] at h2 <;> exact Or.inl h2.symm
    | inside t =>
      simp [request, logArgs, pathspec, argv, Except.map] at h; subst h
      simp at h2
      exact Or.inr ⟨false, t, Or.inr ⟨n, rfl⟩, h2.symm⟩

/-- DR-025 (amended, GHSA-mxxf-jqv8-5x32): "Every call passes `--literal-pathspecs`, so git reads
the path as a path … When the workspace is a directory inside a larger repository, or git cannot
say where it is, a call without a path is limited to it (`-- .`)". Every argv has the flag; a call without a path ends in `-- .`
inside a larger repository and has no pathspec at a repository's top. -/
@[dr_claim "DR-025.c910" "DR-025.c12"]
theorem literal_and_scoped :
    (∀ (sub : Bool) (r : Request) (a : List String), request sub r = .ok a →
      a.take 3 = ["git", "--no-pager", "--literal-pathspecs"]) ∧
    (∀ (s : Bool) (n : Int),
      request true .status = .ok (argv ["status", "--porcelain=v1", "--branch", "--", "."]) ∧
      request true (.diff s .empty) =
        .ok (argv (["diff"] ++ (if s then ["--staged"] else []) ++ ["--", "."])) ∧
      request true (.log n .empty) =
        .ok (argv ["log", "--max-count=" ++ toString (logCount n), "--date=short", prettyFormat,
          "--", "."]) ∧
      request false (.log n .empty) =
        .ok (argv ["log", "--max-count=" ++ toString (logCount n), "--date=short",
          prettyFormat]) ∧
      request false (.diff s .empty) = .ok (argv (["diff"] ++ (if s then ["--staged"] else [])))) := by
  refine ⟨literal_always, fun s n => ⟨rfl, ?_, rfl, rfl, ?_⟩⟩ <;> cases s <;> rfl

/-- DR-025: no handler takes a revision or a range: everything before `--` is a fixed word or a
clamped count, and after it there is at most the one path. -/
@[dr_claim "DR-025.c4"]
theorem no_revision (sub : Bool) (r : Request) (a : List String) (h : request sub r = .ok a) :
    ∃ pre post, a = "git" :: "--no-pager" :: (pre ++ post) ∧ (∀ x ∈ pre, fixedOption x) ∧
      (post = [] ∨ ∃ s, post = ["--", s]) := by
  have hc := fun n => logCount_bounds n
  have hpost : ∃ ps, pathspec sub .empty = .ok ps ∧ (ps = [] ∨ ∃ s, ps = ["--", s]) := by
    cases sub
    · exact ⟨[], rfl, Or.inl rfl⟩
    · exact ⟨["--", "."], rfl, Or.inr ⟨".", rfl⟩⟩
  cases r with
  | status =>
    cases h
    refine ⟨["--literal-pathspecs", "status", "--porcelain=v1", "--branch"], scope sub,
      by simp [argv, statusArgs], ?_, ?_⟩
    · intro x hx; left; simp at hx; rcases hx with rfl | rfl | rfl | rfl <;> simp
    · cases sub
      · exact Or.inl rfl
      · exact Or.inr ⟨".", rfl⟩
  | diff s p =>
    have hpre : ∀ x ∈ ["--literal-pathspecs", "diff"] ++ (if s then ["--staged"] else []),
        fixedOption x := by
      intro x hx; left; cases s <;> simp at hx <;> (try rcases hx with rfl | rfl | rfl) <;>
        simp_all
    simp only [request, diffArgs] at h
    cases p with
    | escape => simp [pathspec, Except.map] at h
    | empty =>
      obtain ⟨ps, hps, hform⟩ := hpost
      simp [hps, Except.map] at h; subst h
      exact ⟨_, ps, by simp [argv], hpre, hform⟩
    | inside t =>
      simp [pathspec, Except.map] at h; subst h
      exact ⟨_, ["--", t], by simp [argv], hpre, Or.inr ⟨t, rfl⟩⟩
  | log n p =>
    simp only [request, logArgs] at h
    have hpre : ∀ x ∈ ["--literal-pathspecs", "log", "--max-count=" ++ toString (logCount n),
        "--date=short", prettyFormat], fixedOption x := by
      intro x hx
      simp at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · left; simp
      · left; simp
      · right; exact ⟨logCount n, (hc n).1, (hc n).2, rfl⟩
      · left; simp
      · left; simp
    cases p with
    | escape => simp [pathspec, Except.map] at h
    | empty =>
      obtain ⟨ps, hps, hform⟩ := hpost
      simp [hps, Except.map] at h; subst h
      exact ⟨_, ps, by simp [argv], hpre, hform⟩
    | inside t =>
      simp [pathspec, Except.map] at h; subst h
      exact ⟨_, ["--", t], by simp [argv], hpre, Or.inr ⟨t, rfl⟩⟩

/-- DR-025: the only subcommands the handlers run are `status`, `diff` and `log`; any other git
command goes through `run_command`, which needs approval. -/
@[dr_claim "DR-025.c5"]
theorem only_three_subcommands (sub : Bool) (r : Request) (a : List String)
    (h : request sub r = .ok a) :
    a[3]? ∈ [some "status", some "diff", some "log"] ∧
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
  simp only [handlerResult, translate, h, ite_true, Bool.false_eq_true, ite_false]

end AutoSE.Tools.Git
