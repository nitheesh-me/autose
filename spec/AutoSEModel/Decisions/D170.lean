/-
Decision #170 (https://github.com/nitheesh-me/autose/discussions/170, from #57): what should a
tool-output preview give up when the cap is smaller than its notice?

The options are stated over a preview function `P` with the shape of `_preview`
(`AutoSE.Tools.Output.preview`: cap, result, saved path) and, for C, the cap the code actually
uses for a configured one (`count_limit`, today `max 1`). The input is the #57 one: a
300-character result that could not be saved, under a cap of 100.

Writing them down showed that the code as it was met none of the three, and that no preview at
all meets DR-011.c2 read with the cap as the bound: the notice alone is longer than 100
characters. A and B are then exclusive at that cap.

Decided: C (#170; the claims are DR-011.c6 and DR-021.c8). The code now raises a configured cap below 300 to 300
(`AutoSE.Tools.Output.floorCap`), and its preview keeps one character of each end even when a
notice leaves no room, so it also meets A as a safety net (`current_code_meets_C`). The code as it
was is kept below as `beforeCap` and `previewBefore` (`code_before_met_none`).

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

/-- Option C, a minimum cap in DR-021: whatever cap is configured, the cap the code uses
(`eff`, the shape of `count_limit`) is at least the floor, `minCap` (300: the longest notice,
about 200 characters with a saved path, and its two blank lines, plus 80 characters of the result,
rounded up). -/
def optionC (eff : Nat → Nat) : Prop := ∀ m, minCap ≤ eff m

/-- `count_limit(value, minimum=1)`, the cap used before #170. -/
def beforeCap (m : Nat) : Nat := max 1 m

/-- The code as it was met none of the options: at a cap of 100 the preview was the notice
alone, 111 characters with no character of the result, and a cap of 100 was used as given. -/
theorem code_before_met_none :
    ¬ optionA previewBefore ∧ ¬ optionB previewBefore ∧ ¬ optionC beforeCap := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.1.1; revert this; unfold result; decide +kernel
  · have := h.1.1; revert this; unfold result; decide +kernel
  · have := h 100; revert this; unfold beforeCap minCap; decide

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

/-- `floor300` is the code's `floorCap`. -/
theorem floor300_is_floorCap : floor300 = floorCap := rfl

/-- At the floor, today's preview meets DR-011.c2 for a result longer than it (400
characters). -/
theorem preview_at_the_floor :
    meetsC2 (List.replicate 400 '@') minCap (preview minCap (List.replicate 400 '@') none) := by
  unfold meetsC2 headAndTail noticeFor minCap; decide +kernel

/-- Today's code meets C, the decision: the cap used is never below 300 (`floorCap`). Its
preview also meets A, keeping both ends even at a cap the floor no longer allows; B cannot hold
alongside A at 100 (`A_conflicts_B`). -/
theorem current_code_meets_C :
    optionC floorCap ∧ optionA preview ∧ ¬ optionB preview := by
  refine ⟨fun m => Nat.le_max_left _ _, ?_, fun h => A_conflicts_B preview ?_ h⟩ <;>
    (unfold optionA headAndTail notice noticeFor result; decide +kernel)

end AutoSE.Decisions.D170
