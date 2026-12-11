/-
Decision #143 (https://github.com/nitheesh-me/autose/discussions/143, draft PR #128): five open
questions on modelling cost in Lean.

The cost model itself is on PR #128's branch, not on `verified-se`, so this file states the
questions over a small explicit abstraction: a cost is a function from input length to steps
(or to measured time, in made-up units), and a check is a property of it.

* Question 1 (quote a DR?) is not a choice between behaviours: every option quotes the same
  proposition, `linear`. Only where it is quoted changes.
* Questions 2 (`cost` or `performance`), 4 (calibrate against `sre`) and 5 (Mathlib) are about
  naming and tooling; they have no proposition.
* Question 3 does: the timing budget and a growth-exponent check are two properties of measured
  times. Writing them down showed that **neither catches a 10× constant-factor slowdown** of a
  linear scan (its growth exponent is still 1). What a growth check adds is catching mild
  super-linear growth at sizes where the budget still passes.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Trace

namespace AutoSE.Decisions.D143

/-- Question 1, every option: the scan's steps are at most `c·n + d` (PR #128 proves it for
`path_tokens` with `c = 154`, `d = 1`). The proposed DR-069 sentence, "Finding the path-like
tokens takes time proportional to the length of the plan and the ledger", says this. -/
def linear (cost : Nat → Nat) : Prop := ∃ c d, ∀ n, cost n ≤ c * n + d

/-- The sizes a timing test runs at. -/
def sizes : List Nat := [1000, 2000, 4000]

/-- Question 3, today's check: each run takes at most 200 baseline passes over the same text. -/
def budgetCheck (base t : Nat → Nat) : Prop := ∀ n ∈ sizes, t n ≤ 200 * base n

/-- Question 3, option A: doubling the input at most triples the time (growth exponent below
log₂ 3 ≈ 1.58; the real threshold would need tuning). -/
def growthCheck (t : Nat → Nat) : Prop := ∀ n ∈ [1000, 2000], t (2 * n) ≤ 3 * t n

/-- A baseline linear pass, a 10× slower linear scan, and a mildly quadratic one. -/
def base (n : Nat) : Nat := n
def tenTimes (n : Nat) : Nat := 10 * n
def mildQuadratic (n : Nat) : Nat := n * n / 50

/-- Neither check catches a 10× constant-factor slowdown. -/
theorem neither_catches_constant_factor :
    budgetCheck base tenTimes ∧ growthCheck tenTimes := by
  unfold budgetCheck growthCheck sizes base tenTimes; decide

/-- The growth check catches mild quadratic growth that the budget lets through at these sizes. -/
theorem growth_catches_what_budget_misses :
    budgetCheck base mildQuadratic ∧ ¬ growthCheck mildQuadratic := by
  unfold budgetCheck growthCheck sizes base mildQuadratic; decide

/-- And the mildly quadratic scan is not linear, so the Lean bound (question 1) would refute it
whatever the timing tests say. -/
theorem mild_quadratic_not_linear : ¬ linear (fun n => n * n) := by
  intro ⟨c, d, h⟩
  have h1 : (c + d + 1) * (c + d + 1) ≤ c * (c + d + 1) + d := h (c + d + 1)
  have h2 : (c + d + 1) * (c + d + 1) = c * (c + d + 1) + (d + 1) * (c + d + 1) := by
    rw [← Nat.add_mul]; congr 1
  have h3 : (d + 1) * (c + d + 1) ≥ d + 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

end AutoSE.Decisions.D143
