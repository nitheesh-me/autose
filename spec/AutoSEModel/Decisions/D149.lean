/-
Decision #149 (https://github.com/nitheesh-me/autose/discussions/149, issue #70): should the
shell check resolve a `~` path, or always refuse it?

Each option is a property of a command check `C` with the shape of `refuse_escaping_command`
(`AutoSE.SmallModels.Shell.refuse`), for the workspace `/home/me/proj` with the home directory
`/home/me`, on two commands: one whose `~` path lands inside the workspace and one whose lands
outside. Both options refuse the second; they differ only on the first.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.SmallModels.Claims

namespace AutoSE.Decisions.D149

open AutoSE.SmallModels AutoSE.SmallModels.Shell

abbrev Check := List String → Option Refusal

/-- Today's check in the workspace `/home/me/proj`. -/
def today : Check := refuse false onMachine (some proj) proj

def inside : List String := ["cat", "~/proj/notes.txt"]
def outside : List String := ["cat", "~/other/notes.txt"]

/-- Option A, DR-084 as written: the check "resolves those that start with `/`, `~` or `..` …
and refuses only what lands outside the workspace." -/
def optionA (C : Check) : Prop := C inside = none ∧ C outside ≠ none

/-- Option B, DR-084 amended: a `~` path is always refused, wherever it lands. -/
def optionB (C : Check) : Prop := C inside = some .home ∧ C outside = some .home

theorem current_code_satisfies_B : optionB today := by
  unfold optionB today inside outside; decide +kernel

theorem current_code_violates_A : ¬ optionA today := by
  unfold optionA today inside outside; decide +kernel

/-- The options conflict on the path that lands inside. -/
theorem options_conflict (C : Check) : optionA C → optionB C → False := by
  intro ⟨ha, _⟩ ⟨hb, _⟩; rw [ha] at hb; cases hb

end AutoSE.Decisions.D149
