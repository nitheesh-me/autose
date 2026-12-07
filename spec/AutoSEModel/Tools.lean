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
@[dr_refutes "DR-007.c3" 15]
theorem overlapping_match_accepted :
    acceptedAsUnique "}\n}\n}".toList "}\n}".toList = true ∧
    occurrences "}\n}\n}".toList "}\n}".toList = [0, 2] := by decide +kernel

end AutoSE.Tools
