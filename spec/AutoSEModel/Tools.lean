/-
The tool layer's pure decisions:

* `ToolExecutor.execute` argument filtering, the schema check and dispatch
  (`src/logic/common/execution.py`), where configured caps are bound with `functools.partial`
  (`src/logic/workflows/stages.py`);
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

/-- What the handler received before GHSA-r238-5fvh-pr53: every model argument but the reserved
ones, over the configured caps. -/
def dispatchBefore (bound model : Args) : Args := partialCall bound (filterArgs model)

/-- What the handler receives for a call whose configured caps are `bound`, when the tool's
schema offers the names `schema`: nothing (the call is refused before the gate) when a model
argument other than the reserved ones is not in the schema. -/
@[py_mirror "logic.common.execution.ToolExecutor.execute"
  "logic.common.execution.ToolExecutor._invoke"
  "logic.common.execution._unexpected_arguments"]
def dispatch (schema : List String) (bound model : Args) : Option Args :=
  let args := filterArgs model
  if args.all (fun kv => kv.1 ∈ schema) then some (partialCall bound args) else none

/-- A reserved argument never reaches the handler from the model. -/
theorem reserved_never_from_model (schema : List String) (bound model args : Args) (k : String)
    (hk : k ∈ reserved) (hb : lookup bound k = none) (h : dispatch schema bound model = some args) :
    lookup args k = none := by
  simp only [dispatch] at h
  split at h
  · cases h
    simp only [lookup, Option.map_eq_none_iff] at hb ⊢
    simp only [partialCall, filterArgs, List.find?_append, Option.or_eq_none_iff]
    constructor
    · rw [List.find?_eq_none]; intro x hx; simp at hx ⊢; intro h; rw [h] at hx; exact hx.2 hk
    · rw [List.find?_eq_none] at hb ⊢; intro x hx; exact hb x (List.mem_filter.mp hx).1
  · cases h

/-- A name the schema does not offer reaches the handler only as configured. -/
theorem unoffered_from_configuration (schema : List String) (bound model args : Args) (k : String)
    (hk : k ∉ schema) (h : dispatch schema bound model = some args) :
    lookup args k = lookup bound k := by
  simp only [dispatch] at h
  split at h
  · rename_i hall
    cases h
    have hnot : (filterArgs model).any (·.1 == k) = false := by
      rw [List.any_eq_false]
      intro x hx hxk
      have := List.all_eq_true.mp hall x hx
      simp at hxk this
      rw [hxk] at this
      exact hk this
    have hcall : (filterArgs model).find? (·.1 == k) = none := by
      rw [List.find?_eq_none]
      intro x hx hxk
      have := List.any_eq_false.mp hnot x hx
      exact this hxk
    simp only [lookup, partialCall, List.find?_append, hcall, Option.none_or]
    congr 1
    induction bound with
    | nil => rfl
    | cons kv rest ih =>
      by_cases hkv : kv.1 = k
      · subst hkv
        have hn : (filterArgs model).any (·.1 == kv.1) = false := hnot
        simp [List.filter, hn]
      · have hne : (kv.1 == k) = false := by simpa using hkv
        by_cases hin : (filterArgs model).any (·.1 == kv.1) = true
        · simp [List.filter, hin, hne, ih]
        · simp [List.filter, hin, hne, ih]
  · cases h

/-- Before the fix, kept as the record of the finding. DR-030 keeps the command timeout as the one
cap that is still set; DR-007 bounds an edit batch. Both are bound with `partial`, so a model
argument replaced them: the handler ran with `timeout = -1` (unlimited) although the
configuration says 120. -/
theorem model_overrides_timeout_before :
    lookup (dispatchBefore [("timeout", 120)] [("command", 0), ("timeout", -1)]) "timeout" =
      some (-1) := by
  decide +kernel

theorem model_overrides_edit_cap_before :
    lookup (dispatchBefore [("max_edits_per_call", 20)] [("max_edits_per_call", -1)])
      "max_edits_per_call" = some (-1) := by decide +kernel

/-- DR-030 (amended, GHSA-r238-5fvh-pr53): "A configured cap holds against the model's arguments:
the executor refuses, before the approval gate, any argument a tool's schema does not offer". A
call with any non-reserved argument outside the schema is refused; one without reaches the handler
with the model's arguments over the configured ones, and every name outside the schema as
configured. (A name the schema offers, such as `fetch_url`'s `max_chars`, is the model's.) -/
@[dr_claim "DR-030.c910"]
theorem unoffered_arguments_refused (schema : List String) (bound model : Args) :
    ((∃ kv ∈ filterArgs model, kv.1 ∉ schema) → dispatch schema bound model = none) ∧
    (∀ args, dispatch schema bound model = some args →
      ∀ k, k ∉ schema → lookup args k = lookup bound k) := by
  refine ⟨?_, fun args h k hk => unoffered_from_configuration schema bound model args k hk h⟩
  rintro ⟨kv, hmem, hnot⟩
  simp only [dispatch]
  split
  · rename_i hall
    exact absurd (by simpa using List.all_eq_true.mp hall kv hmem) hnot
  · rfl

/-- `run_command`'s schema, and `edit_file`'s (from the catalog). -/
def runCommandSchema : List String := ["command", "cwd", "background"]
def editFileSchema : List String := ["path", "edits"]

/-- DR-030: "The context budget (DR-010/DR-022), tool-output bounding (DR-011), session memory
(DR-004) and `command_timeout_seconds` are unchanged, and each accepts `-1` for a repo that knows
better." The timeout `run_command` is called with is the configured one, whatever arguments the
model sends: `timeout` is not in its schema, so a call that names it is refused, and any call that
runs gets the configured value (`-1` included, when the repo set it). What the command does with
it is not this claim's: its own `timeout N` raises the limit up to 600 s (DR-085,
`Slips.own_timeout_honoured`), and a command run in the background has no time limit, as before
(`start_in_background` is given none). -/
@[dr_claim "DR-030.c7"]
theorem configured_timeout_holds :
    (∀ (bound model args : Args), dispatch runCommandSchema bound model = some args →
      lookup args "timeout" = lookup bound "timeout") ∧
    dispatch runCommandSchema [("timeout", 120)] [("command", 0), ("timeout", -1)] = none ∧
    (dispatch runCommandSchema [("timeout", 120)] [("command", 0)]).map (lookup · "timeout") =
      some (some 120) ∧
    (dispatch runCommandSchema [("timeout", -1)] [("command", 0)]).map (lookup · "timeout") =
      some (some (-1)) := by
  refine ⟨fun bound model args h =>
    unoffered_from_configuration runCommandSchema bound model args "timeout" (by decide) h,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- DR-007: "a target file path plus an array of one to twenty `{old_str, new_str}` replacement
pairs in a single call." Proved here: the batch cap `edit_file` runs with is the configured one (20
unless the repo sets it), since a model's `max_edits_per_call` is refused, not applied. That the
handler rejects a batch over the cap is `_validate_batch_shape`'s, tested in `tests/`. -/
@[dr_claim "DR-007.c1"]
theorem configured_edit_cap_holds :
    (∀ (bound model args : Args), dispatch editFileSchema bound model = some args →
      lookup args "max_edits_per_call" = lookup bound "max_edits_per_call") ∧
    dispatch editFileSchema [("max_edits_per_call", 20)] [("max_edits_per_call", -1)] = none := by
  refine ⟨fun bound model args h =>
    unoffered_from_configuration editFileSchema bound model args "max_edits_per_call" (by decide) h,
    by decide +kernel⟩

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
