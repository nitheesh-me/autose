/-
Removing the validate stage's scratch directory (DR-008, as amended for GHSA-5944-p5v6-v4x2):
`_remove_scratch` and `scratch_is_link` in `src/logic/workflows/staged.py` and `stages.py`.

The workspace is abstracted to its top level, a list of names and what each is: a directory, a
file, or a link to another top-level name (`"."` is the workspace itself). That is the level the
cleanup decides on: it names one entry, `.autose-scratch`, and before the fix followed it once
with `workspace.resolve`. What is inside a directory is not modelled; `shutil.rmtree` removes a
link inside the tree as a link, never its target.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.Scratch

/-- One top-level entry of the workspace. -/
inductive Entry where
  | dir
  | file
  | link (target : String)
  deriving DecidableEq, Repr

/-- The workspace's top level: each name and its entry. -/
abbrev Top := List (String × Entry)

/-- `VALIDATE_SCRATCH_DIRECTORY`. -/
def scratch : String := ".autose-scratch"

/-- What `name` is in the workspace, if it is there. -/
def lookup (fs : Top) (name : String) : Option Entry :=
  (fs.find? (fun e => e.1 == name)).map (·.2)

/-- `shutil.rmtree(p, ignore_errors=True)`: `"."` is the workspace root, and removing it removes
everything; a directory is removed; a file, or nothing, is an error that is ignored. -/
def rmtree (fs : Top) (p : String) : Top :=
  if p == "." then []
  else match lookup fs p with
    | some .dir => fs.filter (fun e => e.1 != p)
    | _ => fs

/-- `scratch_is_link`. -/
@[py_mirror "logic.workflows.stages.scratch_is_link"]
def scratchIsLink (fs : Top) : Bool :=
  match lookup fs scratch with
  | some (.link _) => true
  | _ => false

/-- Before the fix: `shutil.rmtree(workspace.resolve(".autose-scratch"))`, which follows the link
once (to a name inside the workspace; `resolve` raises, and the cleanup does nothing, for one that
leaves it). -/
def removeScratchBefore (fs : Top) : Top :=
  match lookup fs scratch with
  | some (.link t) => rmtree fs t
  | _ => rmtree fs scratch

/-- `_remove_scratch`: a link is left alone; otherwise the entry itself is removed. -/
@[py_mirror "logic.workflows.staged._remove_scratch"]
def removeScratch (fs : Top) : Top :=
  if scratchIsLink fs then fs else rmtree fs scratch

/-- `validate_scratch_guard`'s first check: nothing is written while the entry is a link. The rest
of the guard (a path strictly inside the directory) is `Tools.Stages.validateWriteAllowed`. -/
@[py_mirror "logic.workflows.stages.validate_scratch_guard"]
def guardAllowsAny (fs : Top) : Bool := !scratchIsLink fs

/-- The finding, before the fix: `.autose-scratch -> src` and the cleanup deletes `src`. Kept as
the record of GHSA-5944-p5v6-v4x2. -/
theorem remove_scratch_deletes_link_target_before :
    lookup (removeScratchBefore [(scratch, .link "src"), ("src", .dir), ("app.py", .file)]) "src"
      = none ∧
    removeScratchBefore [(scratch, .link "."), ("src", .dir)] = [] := by
  decide +kernel

theorem lookup_filter_other (fs : Top) (p n : String) (h : n ≠ p) :
    lookup (fs.filter (fun e => e.1 != p)) n = lookup fs n := by
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨name, entry⟩ := e
    by_cases hp : name = p
    · subst hp
      have hn : (name == n) = false := by simp; exact fun h' => h h'.symm
      simp [List.filter, lookup, List.find?, hn] at ih ⊢
      exact ih
    · have hp' : (name != p) = true := by simp [bne_iff_ne]; exact hp
      by_cases hn : name = n
      · subst hn; simp [List.filter, hp', lookup, List.find?]
      · have hn' : (name == n) = false := by simp; exact hn
        simp [List.filter, hp', lookup, List.find?, hn'] at ih ⊢
        exact ih

/-- **DR-008.c7**: the cleanup changes nothing but `.autose-scratch` itself, whatever the
workspace holds and whatever `.autose-scratch` is; when it is a link, not even that. And while it
is a link, the validate stage writes nothing. -/
@[dr_claim "DR-008.c7"]
theorem scratch_link_is_not_scratch :
    (∀ fs : Top, ∀ n, n ≠ scratch → lookup (removeScratch fs) n = lookup fs n) ∧
    (∀ fs : Top, scratchIsLink fs = true → removeScratch fs = fs ∧ guardAllowsAny fs = false) := by
  refine ⟨?_, ?_⟩
  · intro fs n hn
    unfold removeScratch
    split
    · rfl
    · have hdot : (scratch == ".") = false := by decide
      simp only [rmtree, hdot, Bool.false_eq_true, ↓reduceIte]
      split
      · exact lookup_filter_other fs scratch n hn
      · rfl
  · intro fs h
    simp [removeScratch, guardAllowsAny, h]

end AutoSE.Tools.Scratch
