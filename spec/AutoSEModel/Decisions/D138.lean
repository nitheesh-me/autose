/-
Decision #138 (https://github.com/nitheesh-me/autose/discussions/138, issue #21): should a
silent model in Execute be nudged twice (DR-019) or five times?

Each option is a property of an agent loop `L` with the shape of `BaseAgent._iterate`
(`AutoSE.AgentLoop.iterate`), observed on a model that never says anything: eight empty replies
(more than either option uses), first in a stage that need not change files, then in one that
must (`requires_changes`, Execute). A sub-property records what option A keeps: the "make the
changes" nudge still fires when the model answers in text but changed nothing. Decided: A; the
code keeps option A since #21's fix (before it, option B, kept here with `emptyChangeNudge`).

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.AgentLoop.Loop

namespace AutoSE.Decisions.D138

open AutoSE.AgentLoop

/-- An agent loop: configuration, the model's replies, start state. -/
abbrev Loop := Cfg → List Reply → St → End × St

/-- A model that returns nothing, eight times. -/
def silent : List Reply := List.replicate 8 (.ok {})

/-- A model that answers "Done." without calling a tool, eight times. -/
def talksOnly : List Reply := List.replicate 8 (.ok { content := "Done." })

/-- On a silent model the call ends `empty_answer` after exactly `n` nudges. -/
def endsEmptyAfter (L : Loop) (rc : Bool) (n : Nat) : Prop :=
  let r := L { requiresChanges := rc } silent {}
  r.1 = .result ⟨"", .emptyAnswer⟩ ∧ nudgeCount r.2 = n

/-- Option A, DR-019: "This is bounded at two nudges per agent call by default. After that the
call ends with its existing `empty_answer` outcome". Two nudges, in every stage. -/
def optionA (L : Loop) : Prop := endsEmptyAfter L false 2 ∧ endsEmptyAfter L true 2

/-- Option B, DR-019 amended: in a stage that must change files, the three "make the changes"
nudges (`_MAX_NO_CHANGE_NUDGES`) come on top, so a silent model is asked five times. -/
def optionB (L : Loop) : Prop := endsEmptyAfter L false 2 ∧ endsEmptyAfter L true 5

/-- What option A keeps (DR-085 item 9's nudge): in Execute, a text answer that changed nothing
is still asked to make the changes. -/
def changeNudgeOnText (L : Loop) : Prop :=
  Event.changeNudged ∈ (L { requiresChanges := true } talksOnly {}).2.events

/-- Decided: A (#21). Today's loop satisfies option A (see `silent_nudged_twice_everywhere`). -/
theorem current_code_satisfies_A : optionA iterate := by
  unfold optionA endsEmptyAfter; decide +kernel

/-- So today's loop violates option B. -/
theorem current_code_violates_B : ¬ optionB iterate := by
  unfold optionB endsEmptyAfter; decide +kernel

/-- The loop before the decision (`emptyChangeNudge`) satisfied option B: in Execute the silent
model got five nudges. -/
theorem code_before_satisfied_B :
    optionB (fun cfg => iterate { cfg with emptyChangeNudge := true }) := by
  unfold optionB endsEmptyAfter; decide +kernel

/-- Today's loop has the nudge option A keeps. -/
theorem current_code_nudges_text_without_changes : changeNudgeOnText iterate := by
  unfold changeNudgeOnText; decide +kernel

/-- The options conflict: two nudges and five nudges on the same silent model. -/
theorem options_conflict (L : Loop) : optionA L → optionB L → False := by
  intro ⟨_, _, ha⟩ ⟨_, _, hb⟩
  rw [ha] at hb; cases hb

end AutoSE.Decisions.D138
