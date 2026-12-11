/-
Decision #145 (https://github.com/nitheesh-me/autose/discussions/145, issue #22): when a stream
drops part-way and is re-sent, what should the person see?

A stream is a function `S` with the shape of `OpenAICompatibleChatModel.stream`
(`AutoSE.AgentLoop.openaiStream`): what the endpoint did gives the chunks and the number of
requests. A marker `M` says whether the screens mark the text already shown as replaced; it is
a small explicit abstraction, since no such event exists in the code today (the model's `Chunk`
has no field for it), so today's `M` is `fun _ => false`.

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

/-- Today's stream satisfies B, not A (no marker). -/
theorem current_code_satisfies_B : optionB openaiStream (fun _ => false) := by
  unfold optionB recovers actedOn dropped; decide +kernel

theorem current_code_violates_A : ¬ optionA openaiStream (fun _ => false) := by
  intro ⟨_, h⟩; cases h

/-- Today's stream violates DR-014.c3 (the witness `dropped_stream_second_generation`). -/
theorem current_code_violates_dr014 : ¬ dr014 openaiStream := by
  intro h
  have := h dropped
  revert this; unfold shown actedOn dropped; decide +kernel

/-- Text streamed before the drop is already on screen: the person saw `"Hel"` first. -/
def keepsShown (S : Stream) : Prop := ∃ rest, shown S dropped = "Hel" :: rest

/-- Today's stream keeps what it showed ("Anything already shown stays shown"). -/
theorem current_code_keeps_shown : keepsShown openaiStream :=
  ⟨[], by unfold shown dropped; decide +kernel⟩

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
