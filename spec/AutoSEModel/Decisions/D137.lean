/-
Decision #137 (https://github.com/nitheesh-me/autose/discussions/137, issue #3, #17 pair 3):
where should a `design` loopback go in a craft run, Plan or Execute?

Each option is a property of a routing function `r` with the shape of `_resolve_target`
(`AutoSE.resolveTarget`): the stage the validator named, and the stages the tier has, give the
stage the run loops back to. Option C ("wait for DR-083") is a scheduling choice, not a
behaviour, so it has no `Prop`: until then the code keeps option B.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Verdict

namespace AutoSE.Decisions.D137

open AutoSE

/-- A loopback router: stated target, available stages, chosen stage. -/
abbrev Router := Option Stage → List Stage → Stage

/-- Option A, DR-017: "A loopback target naming a stage the running tier does not have —
`design` under `craft` — is routed to the earliest stage that exists rather than failing the
runner." -/
def optionA (r : Router) : Prop :=
  ∀ s first rest, s ∉ first :: rest → r (some s) (first :: rest) = first

/-- Option B, DR-032 and the code: "A validator that asks to loop back to `design` is routed to
Execute". A missing stage goes to Execute whenever the tier has one. -/
def optionB (r : Router) : Prop :=
  ∀ s av, s ∉ av → .execute ∈ av → r (some s) av = .execute

/-- Today's `_resolve_target` satisfies option B. -/
theorem current_code_satisfies_B : optionB resolveTarget := by
  intro s av hs he
  cases s <;> simp_all [resolveTarget]

/-- Today's `_resolve_target` violates option A: in craft, `design` goes to Execute, not Plan
(the same witness as `craft_design_goes_to_execute_before`). -/
theorem current_code_violates_A : ¬ optionA resolveTarget := by
  intro h
  have := h .design .plan [.execute] (by decide)
  revert this; decide +kernel

/-- The two options conflict: no router does both, because craft's earliest stage is Plan. -/
theorem options_conflict (r : Router) : optionA r → optionB r → False := by
  intro ha hb
  have h1 := ha .design .plan [.execute] (by decide)
  have h2 := hb .design [.plan, .execute] (by decide) (by decide)
  rw [h1] at h2; cases h2

end AutoSE.Decisions.D137
