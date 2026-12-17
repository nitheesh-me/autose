/-
DR-016 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import PyExtracted.Src.Logic.Inference.Openai_compatible

namespace AutoSE.DR.DR_016

open Py Py.Effects

/-- A field's text when it is a non-empty string. -/
def nonEmptyStr (v : Value) : Option String :=
  match v.asStr? with
  | some s => if s = "" then none else some s
  | none => none

/-- The loop state of `_reasoning_of`, one step. -/
abbrev Step := ForInStep (Option String × Value)

/-- What one step gives: the field's text, when it is a non-empty string; else it goes on. -/
def StepQ (v0 : Value) : Step → Prop
  | .done (some x, _) => v0.asStr? = some x ∧ x ≠ ""
  | .done (none, _) => False
  | .yield (o, _) => o = none ∧ nonEmptyStr v0 = none

/-- One step of the loop over the fields. -/
theorem step_triple (v : Value) :
    Triple (fun _ => True) (do
      let d ← (if v.isa "str" = true then (do let v1 ← (fromValue v : M String); Py.__bool__ v1)
               else pure false)
      if d = true then (do let s ← (fromValue v : M String); pure (ForInStep.done (some s, v)))
      else pure (ForInStep.yield ((none : Option String), v)) : M Step) (StepQ v) (fun _ => True) := by
  by_cases hs : v.isa "str" = true
  · simp only [hs, ite_true, bind_assoc, Py.bool_string, pure_bind]
    refine triple_bind (triple_fromValue_string v) fun s hv => ?_
    by_cases he : s = ""
    · subst he
      have : Py.truthy ("" : String) = false := rfl
      simp only [this, Bool.false_eq_true, ite_false]
      exact triple_pure _ ⟨rfl, by simp [nonEmptyStr, hv]⟩
    · have : Py.truthy s = true := by simp [Py.truthy, Truthy.truthy, he]
      simp only [this, ite_true]
      refine triple_bind (triple_fromValue_string _) fun s' hs' => triple_pure _ ?_
      rw [hv] at hs'; cases hs'; exact ⟨hv, he⟩
  · have hb : (v.isa "str") = false := by simpa using hs
    simp only [hb, Bool.false_eq_true, ite_false, pure_bind]
    refine triple_pure _ ⟨rfl, ?_⟩
    cases v <;> simp_all [nonEmptyStr, Value.isa, Value.typeName, Py.Value.asStr?, Value.tagged?]

def fields : List String := ["reasoning", "reasoning_content", "thinking"]

/-- DR-016.c1 on the extracted `_reasoning_of`, the loop over the fields (`triple_forIn_prefix`):
it reads whichever of the known fields the runtime used. The result is empty only when every known
field is absent or not a non-empty string, and otherwise it is one field's text (a `str`, or a
`str` subclass's object). -/
@[dr_claim "DR-016.c1"]
theorem reasoning_of_reads (payload : Dict Value Value) :
    Triple (fun _ => True) (Py.«logic».«inference».«openai_compatible».«_reasoning_of» payload)
      (fun r => (r = "" ↔ ∀ f ∈ fields, nonEmptyStr (payload.getD (.str f) .none) = none) ∧
        (r ≠ "" → ∃ f ∈ fields, (payload.getD (.str f) .none).asStr? = some r)) (fun _ => True) := by
  unfold Py.«logic».«inference».«openai_compatible».«_reasoning_of»
  simp only [Py.«logic».«inference».«openai_compatible».«_REASONING_FIELDS»]
  let Inv : List String → Option String × Value → Prop := fun done s => match s.1 with
    | none => ∀ f ∈ done, nonEmptyStr (payload.getD (.str f) .none) = none
    | some x => done = fields ∧ x ≠ "" ∧ ∃ f ∈ fields, (payload.getD (.str f) .none).asStr? = some x
  refine triple_bind (triple_forIn_prefix _ fields Inv ?_ _ (by simp [Inv])) fun s hs => ?_
  · intro done f rest st hsplit hinv
    have hf : f ∈ fields := by rw [← hsplit]; simp
    refine triple_weaken (step_triple (payload.getD (.str f) .none)) (fun step hq => ?_) (fun _ h => h)
    rcases step with ⟨o, v⟩ | ⟨o, v⟩
    · cases o with
      | none => exact hq.elim
      | some x => exact ⟨rfl, hq.2, f, hf, hq.1⟩
    · obtain ⟨rfl, hn⟩ := hq
      show ∀ f' ∈ done ++ [f], _
      intro f' hf'
      rcases List.mem_append.mp hf' with h | h
      · cases ho : st.1 with
        | none => simp only [Inv, ho] at hinv; exact hinv f' h
        | some x =>
          simp only [Inv, ho] at hinv
          have := congrArg List.length (hinv.1 ▸ hsplit)
          simp at this
      · simp at h; subst h; exact hn
  · cases ho : s.1 with
    | none =>
      simp only [Inv, ho] at hs
      exact triple_pure _ ⟨⟨fun _ => hs, fun _ => rfl⟩, fun h => absurd rfl h⟩
    | some x =>
      simp only [Inv, ho] at hs
      obtain ⟨_, hx, f, hf, hg⟩ := hs
      refine triple_pure _ ⟨⟨fun h => absurd h hx, fun h => ?_⟩, fun _ => ⟨f, hf, hg⟩⟩
      have := h f hf
      simp [nonEmptyStr, hg, hx] at this

end AutoSE.DR.DR_016
