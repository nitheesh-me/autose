/-
The cost of `search_files` on a pattern that backtracks (Tools-903, GHSA-p6jh-83vx-6xxf).

`search_files` compiles the pattern the model wrote and runs `regex.search(line)` on every line
of every file, in the agent's own process, with no time bound and no look at the cancel token.
Python's `re` is a backtracking matcher: on `(a+)+$` and a line of `m` letters `a` followed by
anything else, it tries every way of splitting the letters between the group's repetitions
before it gives up. The model abstracts the line to `m` (the letters) and counts the steps of
that search; the count doubles with each letter.

One step is one character the inner `a+` takes or tests, or one test of `$`. `groupC m` is the
cost of one attempt of the group `(a+)` followed by the rest of the pattern, with `m` letters
left: the inner `a+` scans its letters (`m + 1` tests, counting the one that stops it), then, for
each length it could have taken, longest first, tries the rest: another repetition of the group,
and when that fails, `$`. Both fail, because the line goes on after the letters.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.SearchCost

/-- `(groupC m, tailsC m)`: the cost of the group's attempt with `m` letters left, and
`tailsC m = Σ_{j < m} (groupC j + 1)`, the cost of trying the rest after each split. -/
def costs : Nat → Nat × Nat
  | 0 => (1, 0)
  | m + 1 =>
    let (g, t) := costs m
    let t' := t + g + 1
    (m + 2 + t', t')

def groupC (m : Nat) : Nat := (costs m).1

theorem costs_shape : ∀ m, (costs m).1 = m + 1 + (costs m).2
  | 0 => rfl
  | m + 1 => by simp [costs]

/-- Each letter doubles the work: `groupC (m + 1) = 2 * groupC m + 2`. -/
theorem groupC_succ (m : Nat) : groupC (m + 1) = 2 * groupC m + 2 := by
  have h := costs_shape m
  simp only [groupC, costs] at *
  omega

theorem groupC_ge_pow : ∀ m, 2 ^ m ≤ groupC m
  | 0 => by decide
  | m + 1 => by rw [groupC_succ, Nat.pow_succ]; have := groupC_ge_pow m; omega

/-- `search_files` before a fix, on the lines of the files it reads (each line abstracted to its
run of letters `a`): one `regex.search(line)` per line, and nothing else bounds it. The pattern
is `(a+)+$`; a line that has no letters costs one step. A search starting at a later position
of the line costs no less, so only the first position is counted (a lower bound). -/
@[py_mirror "logic.common.tools.filesystem.search_files"]
def searchFilesC (lines : List Nat) : Nat := (lines.map groupC).sum

/-- The text a search reads: each line's letters and the character that ends it. -/
def size (lines : List Nat) : Nat := (lines.map (· + 1)).sum

theorem one_line_exponential (m : Nat) : 2 ^ m ≤ searchFilesC [m] := by
  simp [searchFilesC]; exact groupC_ge_pow m

theorem sq_lt_pow : ∀ k, (k + 5) * (k + 5) < 2 ^ (k + 5)
  | 0 => by decide
  | k + 1 => by
    have ih := sq_lt_pow k
    rw [show k + 1 + 5 = (k + 5) + 1 by omega, Nat.pow_succ]
    have e : (k + 5 + 1) * (k + 5 + 1) = (k + 5) * (k + 5) + 2 * k + 11 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    have h : 2 * k + 11 ≤ (k + 5) * (k + 5) := by
      simp only [Nat.add_mul, Nat.mul_add]; omega
    omega

/-- `2 ^ m` outgrows any `c * (m + 1) + d`: take `m = c + d + 5`. -/
theorem pow_gt_linear (c d : Nat) : ∃ m, c * (m + 1) + d < 2 ^ m := by
  refine ⟨c + d + 5, ?_⟩
  have h3 := sq_lt_pow (c + d)
  have h1 : c * (c + d + 5 + 1) + d ≤ (c + d) * (c + d + 5 + 1) := by
    rw [Nat.add_mul]
    have : d ≤ d * (c + d + 5 + 1) := Nat.le_mul_of_pos_right d (by omega)
    omega
  have h2 : (c + d) * (c + d + 5 + 1) ≤ (c + d + 5) * (c + d + 5) := by
    generalize c + d = s
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
  omega

/-- **Refutes DR-030.c901** ("`shell.command_timeout_seconds` is the one place a stop cannot
reach"): `search_files` is another, and it has no timeout either. Read as a bound: no
`c * size + d` bounds the steps of one `search_files` call, since a single line of `m` letters
costs at least `2 ^ m`. Python's `re` holds the GIL for the whole `search`, so nothing else in
the process runs meanwhile: neither the dashboard's Stop nor any other session. -/
@[dr_refutes "DR-030.c901" "GHSA-p6jh-83vx-6xxf"]
theorem search_not_bounded :
    ¬ ∃ c d : Nat, ∀ lines : List Nat, searchFilesC lines ≤ c * size lines + d := by
  intro ⟨c, d, h⟩
  obtain ⟨m, hm⟩ := pow_gt_linear c d
  have h1 := h [m]
  have h2 := one_line_exponential m
  simp [size] at h1
  omega

/-- Thirty letters already cost more than three billion steps. -/
theorem thirty_letters : 3 * 10 ^ 9 ≤ searchFilesC [30] := by
  have := one_line_exponential 30
  have h : groupC 30 = 3 * 2 ^ 30 - 2 := by decide
  simp [searchFilesC, h]

end AutoSE.Tools.SearchCost
