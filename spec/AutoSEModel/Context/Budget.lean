/-
Budget arithmetic for one request (DR-010, DR-022): `reserved_output_for`,
`ContextBudget._message_budget`, `ContextBudget.prepare` and `max_output_tokens`
(`src/logic/common/context.py`), the token estimator, and the run-time truncation check
(`_looks_truncated` and its once-per-call flag in `BaseAgent._iterate`, `src/logic/common/agent.py`).

Abstractions, each checked by a differential test:
* The safety factor is the rational `sfNum / sfDen` (`sfDen ≤ sfNum`). Python divides by a float
  (`math.floor(input_budget / 1.1)`), which can land one token *below* the exact quotient (for
  33 / 1.1 it gives 29, not 30) and never above it, so the Python budget is at most the modelled
  one and every soundness theorem below carries over. The test asserts exactly that bracket.
* The reserved-output fraction is the rational `fNum / fDen`; the tests draw dyadic fractions,
  for which `int(limit * fraction)` is exact.
* `EVICTION_REFILL_FRACTION` (0.75) is `* 3 / 4`, exact in binary.
* A message list's estimate is additive (`AutoSE.Context.est`), and the round-pruning used when no
  limit is declared is not modelled (`Prepared.rounds`).
-/
import AutoSEModel.Context

namespace AutoSE.Context.Budget
open AutoSE.Context

/-- Python's `x if x and x > 0 else None` on an optional count. -/
def pos : Option Nat → Option Nat
  | some (n + 1) => some (n + 1)
  | _ => none

/-- `reserved_output_for(limit, fraction=fNum/fDen, minimum=lo, maximum=hi)`. -/
@[py_mirror "logic.common.context.reserved_output_for"]
def reservedOutputFor (limit : Option Nat) (fNum fDen lo hi : Nat) : Nat :=
  match pos limit with
  | none => hi
  | some l => max lo (min (l * fNum / fDen) hi)

/-- `ContextBudget._message_budget`: reserve output first, then divide by the safety factor,
then subtract the tool schemas. `none` is `ContextBudgetError`. -/
@[py_mirror "logic.common.context.ContextBudget._message_budget"]
def messageBudget (limit reserved sfNum sfDen tools : Nat) : Option Nat :=
  if limit ≤ reserved then none
  else if (limit - reserved) * sfDen / sfNum ≤ tools then none
  else some ((limit - reserved) * sfDen / sfNum - tools)

/-- `ContextBudget.max_output_tokens`: the `max_tokens` a request carries. -/
@[py_mirror "logic.common.context.ContextBudget.max_output_tokens"]
def maxOutputTokens (limit : Option Nat) (reserved : Nat) : Option Nat :=
  match pos limit with
  | none => none
  | some _ => if reserved = 0 then none else some reserved

inductive Prepared where
  | rounds              -- no declared limit: `_prune_rounds`, not modelled here
  | sent (ms : List Msg)
  | refused             -- `ContextBudgetError`
  deriving DecidableEq, Repr

/-- The fitting step once a message budget exists. -/
def prepareWith (ms : List Msg) (req : Option Nat) (mb : Nat) : Prepared :=
  if ms = [] then .sent []
  else if est ms ≤ mb then .sent ms
  else match fit ms req mb (max 1 (mb * 3 / 4)) with
    | some f => .sent f
    | none => .refused

/-- `ContextBudget.prepare`, on the first fit of a call (no cached window start). `req` is its
`request_index`. -/
@[py_mirror "logic.common.context.ContextBudget.prepare"]
def prepare (ms : List Msg) (req : Option Nat) (limit : Option Nat)
    (reserved sfNum sfDen tools : Nat) : Prepared :=
  match pos limit with
  | none => .rounds
  | some l =>
    match messageBudget l reserved sfNum sfDen tools with
    | none => .refused
    | some mb => prepareWith ms req mb

/-! ### `_fit` never returns more than its budget -/

theorem keepNewest_fold (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat) :
    ∀ (xs : List Tagged) (acc : List Tagged × Bool),
      est (assemble system request latest acc.1) ≤ t →
      est (assemble system request latest
        (xs.foldl (keepStep system request latest t) acc).1) ≤ t := by
  intro xs
  induction xs with
  | nil => intro acc h; simpa using h
  | cons g gs ih =>
    intro acc h
    simp only [List.foldl_cons]
    apply ih
    by_cases h2 : acc.2 = true
    · simp only [keepStep, h2, ite_true]; exact h
    · by_cases h3 : est (assemble system request latest (g :: acc.1)) > t
      · simp only [keepStep, h2, h3, ite_true]; exact h
      · simp only [keepStep, h2, h3]; exact Nat.le_of_not_gt h3

theorem keepNewest_le (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat)
    (gs : List Tagged) (h : est (system ++ [request] ++ latest) ≤ t) :
    est (assemble system request latest (keepNewest system request latest t gs)) ≤ t := by
  unfold keepNewest
  exact keepNewest_fold system request latest t gs.reverse ([], false)
    (by simpa [assemble] using h)

/-- The history filled in after a round that did not fit (#81) keeps within the target too. -/
theorem keepFill_le (system : List Msg) (request : Msg) (latest : List Msg) (t : Nat)
    (gs : List Tagged) (h : est (system ++ [request] ++ latest) ≤ t) :
    est (assemble system request latest (keepFill system request latest t gs)) ≤ t := by
  have hk := keepNewest_le system request latest t gs h
  unfold keepFill
  simp only
  split
  · exact keepNewest_fold system request latest t _ (_, false) hk
  · exact hk

/-- Whatever `_fit` sends fits the message budget, provided its refill target does. -/
theorem fit_le (ms : List Msg) (req : Option Nat) (budget target : Nat) (ht : target ≤ budget)
    (out : List Msg) (hf : fit ms req budget target = some out) : est out ≤ budget := by
  unfold fit at hf
  cases hr : resolveReq ms req with
  | none => simp [hr] at hf
  | some r =>
    cases hl : (userIdx ms).getLast? with
    | none => simp [hr, hl] at hf
    | some l =>
      simp only [hr, hl] at hf
      generalize (if l != r then [ms[l]!] else []) = latest at hf
      split at hf
      · contradiction
      · rename_i hb
        simp only [Option.some.injEq] at hf
        subst hf
        apply Nat.le_trans (keepFill_le _ _ _ _ _ (by split <;> omega))
        split <;> omega

theorem prepareWith_le (ms out : List Msg) (req : Option Nat) (mb : Nat) (hmb : 0 < mb)
    (h : prepareWith ms req mb = .sent out) : est out ≤ mb := by
  unfold prepareWith at h
  split at h
  · simp only [Prepared.sent.injEq] at h; subst h; simp [est]
  · split at h
    · simp only [Prepared.sent.injEq] at h; subst h; assumption
    · split at h
      · rename_i f hf
        simp only [Prepared.sent.injEq] at h; subst h
        exact fit_le _ _ _ _ (by omega) _ hf
      · contradiction

/-! ### DR-010 -/

/-- DR-010: the estimate is margin-adjusted before it is compared with the limit. Whatever
`prepare` sends, its estimate plus the tool schemas, multiplied by the safety factor, fits in
the window left after reserving output. -/
@[dr_claim "DR-010.c1"]
theorem prepare_sound (ms out : List Msg) (req : Option Nat) (l reserved sfNum sfDen tools : Nat)
    (h : prepare ms req (some l) reserved sfNum sfDen tools = .sent out) :
    (est out + tools) * sfNum ≤ (l - reserved) * sfDen ∧ reserved < l := by
  cases l with
  | zero => simp [prepare, pos] at h
  | succ n =>
    simp only [prepare, pos] at h
    cases hb : messageBudget (n + 1) reserved sfNum sfDen tools with
    | none => rw [hb] at h; contradiction
    | some mb =>
      rw [hb] at h
      simp only at h
      unfold messageBudget at hb
      split at hb
      · contradiction
      · split at hb
        · contradiction
        · simp only [Option.some.injEq] at hb
          have hfits := prepareWith_le ms out req mb (by omega) h
          refine ⟨?_, by omega⟩
          have hq : (n + 1 - reserved) * sfDen / sfNum * sfNum ≤ (n + 1 - reserved) * sfDen :=
            Nat.div_mul_le_self _ _
          have : est out + tools ≤ (n + 1 - reserved) * sfDen / sfNum := by omega
          exact Nat.le_trans (Nat.mul_le_mul_right _ this) hq

/-- DR-010: output capacity is reserved before the input budget is computed, so the input the
request sends (margin-adjusted) and the output it allows (`max_tokens`) together fit the
window: `(estimate + tools) · sf + max_tokens ≤ limit`, the margin applied to input only. -/
@[dr_claim "DR-010.c2"]
theorem output_reserved_first (ms out : List Msg) (req : Option Nat)
    (l reserved sfNum sfDen tools : Nat) (hres : 0 < reserved)
    (h : prepare ms req (some l) reserved sfNum sfDen tools = .sent out) :
    maxOutputTokens (some l) reserved = some reserved ∧
    (est out + tools) * sfNum + reserved * sfDen ≤ l * sfDen := by
  have ⟨h1, h2⟩ := prepare_sound ms out req l reserved sfNum sfDen tools h
  refine ⟨?_, ?_⟩
  · cases l with
    | zero => omega
    | succ n => simp [maxOutputTokens, pos]; omega
  · have : (l - reserved) * sfDen + reserved * sfDen = l * sfDen := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt h2)]
    omega

/-- The reserve scales with the window between its floor and ceiling. -/
theorem reserved_between (limit : Option Nat) (fNum fDen lo hi : Nat) (h : lo ≤ hi) :
    lo ≤ reservedOutputFor limit fNum fDen lo hi ∧ reservedOutputFor limit fNum fDen lo hi ≤ hi := by
  unfold reservedOutputFor
  split <;> omega

/-! ### DR-022: the estimator runs high, and truncation is reported once -/

/-- `HeuristicTokenEstimator.estimate`, over the length of the JSON it serialises. -/
@[py_mirror "logic.common.context.HeuristicTokenEstimator.estimate"]
def estimateLen (n : Nat) : Nat := max 1 ((n + 2) / 3)

/-- DR-022: three characters per token, so the estimate is never below the count at a real
~four characters per token (and covers every character at three). -/
@[dr_claim "DR-022.c6"]
theorem estimate_runs_high (n : Nat) :
    n ≤ 3 * estimateLen n ∧ (n + 3) / 4 ≤ estimateLen n := by
  unfold estimateLen; omega

/-- `_looks_truncated(metrics, usage)`: `estimated` is `metrics.estimated_input_tokens`
(`none` for absent metrics), `prompt` the provider's `prompt_tokens`. `p < e * 0.5` is
`2 * p < e`, exact for any int below 2^53. -/
@[py_mirror "logic.common.agent._looks_truncated"]
def looksTruncated (estimated : Option Nat) (prompt : Int) : Bool :=
  match estimated with
  | none => false
  | some e => if prompt ≤ 0 then false else if e = 0 then false else decide (2 * prompt < e)

/-- The rounds of one `_iterate` call that emit `context_truncated_by_runtime`, by index: the
`truncation_reported` flag starts false and is set by the first emission. -/
def truncationGo : List (Option Nat × Int) → Nat → Bool → List Nat
  | [], _, _ => []
  | r :: rs, i, reported =>
    if !reported && looksTruncated r.1 r.2 then i :: truncationGo rs (i + 1) true
    else truncationGo rs (i + 1) reported

@[py_mirror "logic.common.agent.BaseAgent._iterate"]
def truncationEvents (rounds : List (Option Nat × Int)) : List Nat := truncationGo rounds 0 false

theorem truncationGo_reported (rs : List (Option Nat × Int)) (i : Nat) :
    truncationGo rs i true = [] := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih => simp [truncationGo, ih]

theorem truncationGo_count (rs : List (Option Nat × Int)) (i : Nat) :
    (truncationGo rs i false).length =
      if rs.any (fun r => looksTruncated r.1 r.2) then 1 else 0 := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨e, p⟩ := r
    cases hb : looksTruncated e p
    · simp only [truncationGo, hb, Bool.and_false, Bool.false_eq_true, ite_false, ih,
        List.any_cons, Bool.false_or]
    · simp [truncationGo, hb, truncationGo_reported]

/-- DR-022: a round whose reported prompt is below half the estimate emits
`context_truncated_by_runtime`, and a call emits it at most once: exactly once if any round
looks truncated, never otherwise. -/
@[dr_claim "DR-022.c5"]
theorem truncation_once_per_call (rounds : List (Option Nat × Int)) :
    (∀ e p, looksTruncated (some e) p = true ↔ 0 < p ∧ 2 * p < e) ∧
    (truncationEvents rounds).length =
      if rounds.any (fun r => looksTruncated r.1 r.2) then 1 else 0 := by
  refine ⟨?_, truncationGo_count rounds 0⟩
  intro e p
  unfold looksTruncated
  by_cases hp : p ≤ 0
  · simp [hp]; omega
  · by_cases he : e = 0
    · simp [hp, he]; omega
    · simp [hp, he]; omega

end AutoSE.Context.Budget
