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
@[dr_refutes "DR-030.c7" "GHSA-r238-5fvh-pr53"]
theorem model_overrides_timeout :
    lookup (dispatch [("timeout", 120)] [("command", 0), ("timeout", -1)]) "timeout" = some (-1) := by
  decide +kernel

@[dr_refutes "DR-007.c1" "GHSA-r238-5fvh-pr53"]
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

/-- Every match, overlapping ones included. `_plan_replacement` asks only whether there is a
second start (`content.find(old, start + 1)`), which is `matchCount > 1` (since #15). -/
def matchCount (s pat : List Char) : Nat := (occurrences s pat).length

/-- The edit is accepted as unique when `old` starts at one position and no other. -/
@[py_mirror "logic.common.tools.editing._plan_replacement"]
def acceptedAsUnique (content old : List Char) : Bool := matchCount content old == 1

/-- DR-007: each `old_str` must match "exactly once". Fixed by nitheesh-me/autose#15: an edit
is accepted only when `old_str` starts at exactly one position in the file, overlapping matches
counted, so the place it is applied is the only place it could mean. This is the decision on its
own; that the tool acts on it (an entry with `matchCount ≠ 1` fails the whole call) is the second
part of `Edit.rejects_whole_batch` (DR-007.c4). -/
@[dr_claim "DR-007.c3"]
theorem accepted_only_when_exactly_once (content old : List Char)
    (h : acceptedAsUnique content old = true) : ∃ i, occurrences content old = [i] := by
  simp only [acceptedAsUnique, matchCount, beq_iff_eq] at h
  exact List.length_eq_one_iff.mp h

/-- The #15 witness, now refused: `}\n}` starts at 0 and 2 in `}\n}\n}`. `str.count` says 1
(it skips the overlap), which is what let it through before. -/
theorem overlapping_match_refused :
    acceptedAsUnique "}\n}\n}".toList "}\n}".toList = false ∧
    pyCount "}\n}\n}".toList "}\n}".toList = 1 ∧
    occurrences "}\n}\n}".toList "}\n}".toList = [0, 2] := by decide +kernel

end AutoSE.Tools
