/-
Decision #170 (https://github.com/nitheesh-me/autose/discussions/170, from #57): what should a
tool-output preview give up when the cap is smaller than its notice?

The options are stated over a preview function `P` with the shape of `_preview`
(`AutoSE.Tools.Output.preview`: cap, result, saved path) and, for C, the cap the code actually
uses for a configured one (`count_limit`, today `max 1`). The input is the #57 one: a
300-character result that could not be saved, under a cap of 100.

Writing them down showed that today's code meets none of the three, and that no preview at all
meets DR-011.c2 read with the cap as the bound: the notice alone is longer than 100 characters.
A and B are then exclusive at that cap.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Tools.Output

namespace AutoSE.Decisions.D170

open AutoSE.Tools.Output

abbrev PreviewFn := Nat → Text → Option Text → Text

/-- The #57 result: 300 characters, none of them in the notice. -/
def result : Text := List.replicate 300 '@'

/-- The notice for a result of `n` characters that could not be saved. -/
def noticeFor (n : Nat) : Text := markerText n none

/-- The notice for the #57 result (107 characters). -/
def notice : Text := noticeFor result.length

/-- `out` starts with `r`'s first character and ends with its last. -/
def headAndTail (r out : Text) : Prop :=
  out.head? = r.head? ∧ out.getLast? = r.getLast?

/-- DR-011.c2 for result `r` at cap `m`, "bounded" read as within the cap: beginning, end, the
notice, and no longer than the cap. -/
def meetsC2 (r : Text) (m : Nat) (out : Text) : Prop :=
  headAndTail r out ∧ noticeFor r.length <:+: out ∧ out.length ≤ m

/-- Option A, the preview may exceed a small cap: at a cap of 100 it still has the beginning,
the end and the whole notice (so it is longer than the cap). -/
def optionA (P : PreviewFn) : Prop :=
  headAndTail result (P 100 result none) ∧ notice <:+: P 100 result none

/-- Option B, shorten or drop the notice and path: at a cap of 100 the preview has the beginning
and the end and stays within the cap. -/
def optionB (P : PreviewFn) : Prop :=
  headAndTail result (P 100 result none) ∧ (P 100 result none).length ≤ 100

/-- The floor C would set: the longest notice (181 characters with a saved path) and its two
blank lines, plus 80 characters of the result, rounded up. -/
def minCap : Nat := 300

/-- Option C, a minimum cap in DR-021: whatever cap is configured, the cap the code uses
(`eff`, the shape of `count_limit`) is at least the floor. -/
def optionC (eff : Nat → Nat) : Prop := ∀ m, minCap ≤ eff m

/-- `count_limit(value, minimum=1)`, the cap used today. -/
def todayCap (m : Nat) : Nat := max 1 m

/-- Today's code meets none of the options: at a cap of 100 the preview is the notice alone,
111 characters with no character of the result, and a cap of 100 is used as given. -/
theorem current_code_meets_none :
    ¬ optionA preview ∧ ¬ optionB preview ∧ ¬ optionC todayCap := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.1.1; revert this; unfold result; decide +kernel
  · have := h.1.1; revert this; unfold result; decide +kernel
  · have := h 100; revert this; unfold todayCap minCap; decide

/-- The notice is 107 characters, longer than the cap. -/
theorem notice_longer_than_cap : notice.length = 107 := by
  unfold notice noticeFor result; decide +kernel

/-- The conflict with DR-011.c2 under a cap of 100: no preview, from any function, has the
notice and stays within the cap. -/
theorem c2_unmeetable_at_100 (out : Text) : ¬ meetsC2 result 100 out := by
  rintro ⟨-, hn, hl⟩
  have := hn.length_le
  rw [show noticeFor result.length = notice from rfl, notice_longer_than_cap] at this
  omega

/-- So A and B cannot both hold at that cap. -/
theorem A_conflicts_B (P : PreviewFn) : optionA P → optionB P → False :=
  fun ha hb => c2_unmeetable_at_100 _ ⟨ha.1, ha.2, hb.2⟩

/-- C is satisfiable: a floor of 300 on top of `count_limit`. -/
def floor300 (m : Nat) : Nat := max minCap m

theorem floor300_meets_C : optionC floor300 := fun m => Nat.le_max_left _ _

/-- At the floor, today's preview meets DR-011.c2 for a result longer than it (400
characters). -/
theorem preview_at_the_floor :
    meetsC2 (List.replicate 400 '@') minCap (preview minCap (List.replicate 400 '@') none) := by
  unfold meetsC2 headAndTail noticeFor minCap; decide +kernel

end AutoSE.Decisions.D170
