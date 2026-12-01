/-
The tool layer's pure decisions:

* `ToolExecutor.execute` argument filtering and dispatch (`src/logic/common/execution.py`),
  where configured caps are bound with `functools.partial` (`src/logic/workflows/stages.py`);
* the uniqueness check of a batch edit (`_plan_replacement`, `src/logic/common/tools/editing.py`);
* the undo journal's coalescing (`ChangeJournal.record`, `src/logic/common/changes.py`).
-/
import AutoSEModel.Trace

namespace AutoSE.Tools

/-! ## Executor: configured caps vs model-supplied arguments -/

abbrev Args := List (String × Int)

/-- `_RESERVED_ARGUMENT_NAMES`. -/
def reserved : List String := ["workspace", "processes"]

/-- The dict comprehension that drops reserved names from the model's arguments. -/
def filterArgs (model : Args) : Args := model.filter (fun kv => kv.1 ∉ reserved)

/-- `functools.partial(fn, **bound)(**call)`: call keywords override bound keywords. -/
def partialCall (bound call : Args) : Args :=
  call ++ bound.filter (fun kv => !(call.any (·.1 == kv.1)))

def lookup (args : Args) (k : String) : Option Int := (args.find? (·.1 == k)).map (·.2)

/-- What the handler receives for a call whose configured caps are `bound`. -/
@[py_mirror "logic.common.execution.ToolExecutor.execute"
  "logic.common.execution.ToolExecutor._invoke"]
def dispatch (bound model : Args) : Args := partialCall bound (filterArgs model)

/-- A reserved argument never reaches the handler from the model. -/
theorem reserved_never_from_model (bound model : Args) (k : String) (hk : k ∈ reserved)
    (hb : lookup bound k = none) : lookup (dispatch bound model) k = none := by
  simp only [lookup, Option.map_eq_none_iff] at hb ⊢
  simp only [dispatch, partialCall, filterArgs, List.find?_append, Option.or_eq_none_iff]
  constructor
  · rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; intro h; rw [h] at hx; exact hx.2 hk
  · rw [List.find?_eq_none] at hb ⊢; intro x hx; exact hb x (List.mem_filter.mp hx).1

/-- DR-030 keeps the command timeout as the one cap that is still set; DR-007 bounds an edit
batch. Both are bound with `partial`, so a model argument replaces them: the handler runs with
`timeout = -1` (unlimited) although the configuration says 120. -/
@[dr_refutes "DR-030.command-timeout-kept"]
theorem model_overrides_timeout :
    lookup (dispatch [("timeout", 120)] [("command", 0), ("timeout", -1)]) "timeout" = some (-1) := by
  decide +kernel

@[dr_refutes "DR-007.batch-cap"]
theorem model_overrides_edit_cap :
    lookup (dispatch [("max_edits_per_call", 20)] [("max_edits_per_call", -1)])
      "max_edits_per_call" = some (-1) := by decide +kernel

/-! ## Batch edit: "matches exactly once" -/

/-- Positions where `pat` occurs in `s` (overlapping occurrences included). -/
def occurrences (s pat : List Char) : List Nat :=
  (List.range (s.length + 1)).filter (fun i => pat.isPrefixOf (s.drop i))

/-- `str.count`: non-overlapping occurrences, scanning left to right. -/
def pyCount (s pat : List Char) (fuel : Nat := s.length + 1) : Nat :=
  match fuel with
  | 0 => 0
  | fuel + 1 =>
    match s with
    | [] => if pat.isEmpty then 1 else 0
    | c :: cs =>
      if !pat.isEmpty && pat.isPrefixOf s then 1 + pyCount (s.drop pat.length) pat fuel
      else pyCount cs pat fuel

/-- The edit is accepted as unique when `content.count(old) == 1`. -/
@[py_mirror "logic.common.tools.editing._plan_replacement"]
def acceptedAsUnique (content old : List Char) : Bool := pyCount content old == 1

/-- DR-007: each `old_str` must match "exactly once". `}\n}` occurs twice (overlapping) in
`}\n}\n}`, but `str.count` reports 1, so the edit is applied at the first position. -/
@[dr_refutes "DR-007.unique-match"]
theorem overlapping_match_accepted :
    acceptedAsUnique "}\n}\n}".toList "}\n}".toList = true ∧
    occurrences "}\n}\n}".toList "}\n}".toList = [0, 2] := by decide +kernel

/-! ## Undo journal coalescing -/

abbrev Content := String

structure Change where
  before : Content
  after : Content
  deriving DecidableEq, Repr

/-- `ChangeJournal.record` for one path (restorable snapshots): keep the original `before`,
take the newest `after`; drop the entry when it returns to where it started. -/
@[py_mirror "logic.common.changes.ChangeJournal.record"]
def record (existing : Option Change) (before after : Content) : Option Change :=
  match existing with
  | none => if before == after then none else some ⟨before, after⟩
  | some e => if e.before == after then none else some ⟨e.before, after⟩

/-- `_revert_one`: restore `before` only if the file still holds `after`. -/
def revert (c : Change) (current : Content) : Option Content :=
  if current == c.after then some c.before else none

/-- DR-024: undo "verifies before it writes": it never overwrites content it did not write. -/
@[dr_claim "DR-024.verify-before-write"]
theorem revert_only_own_content (c : Change) (current : Content) (r : Content)
    (h : revert c current = some r) : current = c.after := by
  simp only [revert] at h; split at h <;> simp_all

/-- …but coalescing never compares the new `before` with the held `after`. Within one turn the
agent writes X→Y, the person edits Y→U, the agent edits U→Z: the journal holds X→Z, and undo
restores X, destroying the person's edit U without noticing it. -/
@[dr_refutes "DR-024.never-destroys-user-work"]
theorem coalescing_hides_user_edit :
    let j := record (record none "X" "Y") "U" "Z"
    j = some ⟨"X", "Z"⟩ ∧ (j.bind (revert · "Z")) = some "X" := by decide

end AutoSE.Tools
