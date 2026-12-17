/-
Decision #145 (https://github.com/nitheesh-me/autose/discussions/145, issue #22): when a stream
drops part-way and is re-sent, what should the person see?

A stream is a function `S` with the shape of `OpenAICompatibleChatModel.stream`
(`AutoSE.AgentLoop.openaiStream`): what the endpoint did gives the chunks and the number of
requests. A marker `M` says whether the screens mark the text already shown as replaced.

**Decided: A** (the maintainer's delegate, on the discussion), and done by the PR for #22: the
stream now yields a `resent` chunk before the re-sent answer, which `_stream_round` turns into the
`stream_resent` event that each screen shows. So the code's marker is `marks openaiStream`, read
off the chunks; before the PR there was no such chunk, and its marker was `fun _ => false`
(`openaiStreamBefore`, kept for the record). DR-014.c3 is amended accordingly and proved
(`AutoSE.AgentLoop.resent_once_and_marked`).

Writing the options down showed two things:
* DR-014.c3 as written conflicts with recovering a dropped stream at all
  (`dr014_conflicts_recovery`), so both options amend DR-014; neither keeps the sentence.
* The options are nested, not exclusive: A is B plus the marker.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.AgentLoop.Stream

namespace AutoSE.Decisions.D145

open AutoSE.AgentLoop

abbrev Stream := Wire → List Chunk × Nat
abbrev Marker := Wire → Bool

/-- The issue's case: `"Hel"` streamed, the connection drops, the re-sent request says
`"Goodbye"`. -/
def dropped : Wire := ⟨["Hel"], true, {}, { content := "Goodbye" }⟩

/-- What the person saw, and what the loop acted on. -/
def shown (S : Stream) (w : Wire) : List String := (streamRound (S w).1).1
def actedOn (S : Stream) (w : Wire) : String := (streamRound (S w).1).2.2.content

/-- DR-014.c3 as written: "A streaming round never issues a second request to recover its tool
calls, and the text the user sees is the text of the turn the loop acted on." -/
def dr014 (S : Stream) : Prop :=
  ∀ w, (S w).2 = 1 ∧ String.join (shown S w) = actedOn S w

/-- Recovery (DR-078, #78): after a dropped connection the round goes on with the re-sent
request's answer. -/
def recovers (S : Stream) : Prop := actedOn S dropped = "Goodbye"

/-- Option B: keep the re-send; DR-014 states the exception. -/
def optionB (S : Stream) (_M : Marker) : Prop := recovers S

/-- Option A: keep the re-send, and mark the text already shown as replaced. -/
def optionA (S : Stream) (M : Marker) : Prop := recovers S ∧ M dropped = true

/-- The marker a stream carries: whether its chunks mark the shown text as re-sent. -/
def marks (S : Stream) : Marker := fun w => (S w).1.any (·.resent)

/-- The code now satisfies A, the decision, and so B. -/
theorem current_code_satisfies_A : optionA openaiStream (marks openaiStream) := by
  unfold optionA recovers actedOn marks dropped; decide +kernel

theorem current_code_satisfies_B : optionB openaiStream (marks openaiStream) :=
  current_code_satisfies_A.1

/-- Before #22 the code satisfied B and not A: no chunk marked the re-send. -/
theorem code_before_satisfied_B : optionB openaiStreamBefore (marks openaiStreamBefore) := by
  unfold optionB recovers actedOn dropped; decide +kernel

theorem code_before_violated_A : ¬ optionA openaiStreamBefore (marks openaiStreamBefore) := by
  unfold optionA recovers actedOn marks dropped; decide +kernel

/-- DR-014.c3 as first written is still false of the code, as the decision says it must be: the
text shown includes what was cut off. The amended sentence is what is proved. -/
theorem current_code_violates_dr014 : ¬ dr014 openaiStream := by
  intro h
  have := h dropped
  revert this; unfold shown actedOn dropped; decide +kernel

/-- Text streamed before the drop is already on screen: the person saw `"Hel"` first. -/
def keepsShown (S : Stream) : Prop := ∃ rest, shown S dropped = "Hel" :: rest

/-- The stream keeps what it showed, then shows the re-sent answer below the mark. -/
theorem current_code_keeps_shown : keepsShown openaiStream :=
  ⟨["Goodbye"], by unfold shown dropped; decide +kernel⟩

theorem fold_starts (acc : String) (rest : List String) :
    ∃ t, (rest.foldl (fun r s => r ++ s) acc).toList = acc.toList ++ t := by
  induction rest generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons x xs ih =>
    obtain ⟨t, ht⟩ := ih (acc ++ x)
    exact ⟨x.toList ++ t, by simp only [List.foldl_cons]; rw [ht]; simp⟩

/-- DR-014.c3 as written conflicts with recovery: once `"Hel"` is on screen, the text shown can
equal the answer acted on only if that answer starts with `"Hel"`, and the re-sent request's
answer need not. -/
theorem dr014_conflicts_recovery (S : Stream) :
    dr014 S → recovers S → keepsShown S → False := by
  intro h hr ⟨rest, hs⟩
  have h2 := (h dropped).2
  unfold recovers at hr
  rw [hr, hs] at h2
  have := congrArg String.toList h2
  simp [String.join, List.foldl_cons] at this
  obtain ⟨t, ht⟩ := fold_starts "Hel" rest
  rw [ht] at this
  simp at this

/-- A is B plus the marker. -/
theorem A_implies_B (S : Stream) (M : Marker) : optionA S M → optionB S M := fun h => h.1

end AutoSE.Decisions.D145
