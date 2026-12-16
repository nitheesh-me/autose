/-
DR-005 rules restated on the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Requirements
import AutoSEModel.Py.Effects
import AutoSEModel.Py.ValueLemmas
import AutoSEModel.Py.StrLemmas
import AutoSEModel.Pipeline.Ledger
import PyExtracted.Src.Logic.Workflows.Staged

namespace AutoSE.DR.DR_005

/-- DR-005.c3 on the extracted `unverified_ids`: the IDs a claimed pass is overridden for are
exactly those of the requirements not `Verified`, in order. -/
@[dr_claim "DR-005.c3"]
theorem extracted_unverified_ids (rs : List Py.«logic».«requirements».«Requirement») :
    Py.«logic».«requirements».«unverified_ids» rs =
      pure ((rs.filter (·.«status» != "Verified")).map (·.«id»)) := by
  unfold Py.«logic».«requirements».«unverified_ids»
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp [Py.«logic».«requirements».«Requirement».«is_verified»] at ih ⊢
    by_cases h : r.«status» = "Verified"
    · simp only [h, ↓reduceIte, pure_bind, List.nil_append]
      simpa [h] using ih
    · simp only [h, ↓reduceIte, pure_bind, ← Functor.map_map, ih, map_pure]
      simp [h]

section
open Py Py.Effects

abbrev Req := Py.«logic».«requirements».«Requirement»
/-- The plan's text by requirement ID, as `keep_planned_text` builds it. -/
def pt (planned : List Req) : Dict String String := Dict.ofList (planned.map fun i => (i.id, i.description))
/-- A downstream requirement with the plan's text, when the plan has its ID. -/
def keepOne (planned : List Req) (it : Req) : Req :=
  match (pt planned).get? it.id with
  | none => it
  | some t => { it with description := t }
/-- The downstream text differs from the plan's, other than in whitespace. -/
def differs (planned : List Req) (it : Req) : Bool :=
  match (pt planned).get? it.id with
  | none => false
  | some t => Str.splitWs t != Str.splitWs it.description

/-- The extracted `keep_planned_text`, over the elements done (`triple_forIn_prefix`). -/
theorem keep_planned_text_eq (planned downstream : List Req) :
    Triple (fun _ => True) (Py.«logic».«requirements».«keep_planned_text» planned downstream)
      (fun r => r.1 = downstream.map (keepOne planned) ∧
        r.2 = (downstream.filter (differs planned)).map (·.id)) (fun _ => True) := by
  unfold Py.«logic».«requirements».«keep_planned_text»
  simp only []
  refine triple_bind (triple_forIn_prefix _ downstream
    (fun done (s : List Req × List String × Option String) => s.1 = done.map (keepOne planned) ∧
      s.2.1 = (done.filter (differs planned)).map (·.id)) ?_ _ ⟨rfl, rfl⟩)
    fun s hs => triple_pure _ hs
  intro done it rest s _ ⟨h1, h2⟩
  simp only [eq_list_string, pure_bind]
  cases hg : (Dict.ofList (planned.map fun i => (i.id, i.description))).get? it.id with
  | none =>
    simp only [Option.isNone_none, ite_true]
    refine triple_pure _ ⟨?_, ?_⟩
    · simp [h1, keepOne, pt, hg]
    · simp [h2, differs, pt, hg]
  | some t =>
    simp only [Option.isNone_some, Bool.false_eq_true, ite_false, narrow]
    by_cases hd : (Str.splitWs t == Str.splitWs it.description) = true
    · simp only [hd, Bool.not_true, Bool.false_eq_true, ite_false]
      refine triple_pure _ ⟨?_, ?_⟩
      · simp [h1, keepOne, pt, hg]
      · have hf : differs planned it = false := by
          have he : Str.splitWs t = Str.splitWs it.description := by simpa using hd
          simp [differs, pt, hg, he]
        simp [h2, hf]
    · have hd' : (Str.splitWs t == Str.splitWs it.description) = false := by simpa using hd
      simp only [hd', Bool.not_false, ite_true]
      refine triple_pure _ ⟨?_, ?_⟩
      · simp [h1, keepOne, pt, hg]
      · have hf : differs planned it = true := by
          have hne : Str.splitWs t ≠ Str.splitWs it.description := by simpa using hd
          simp [differs, pt, hg, hne]
        simp [h2, hf]

/-- DR-005.c6 and c7 on the extracted `keep_planned_text`: every downstream requirement comes back
with its own ID, status and evidence, and the plan's text when the plan has its ID; the IDs it
reports as given other text are those whose text differs from the plan's other than in whitespace
(`str.split()`), in order. -/
@[dr_claim "DR-005.c6" "DR-005.c7"]
theorem extracted_keeps_planned_text (planned downstream : List Req) :
    Triple (fun _ => True) (Py.«logic».«requirements».«keep_planned_text» planned downstream)
      (fun r => r.1 = downstream.map (keepOne planned) ∧
        r.2 = (downstream.filter (differs planned)).map (·.id)) (fun _ => True) :=
  keep_planned_text_eq planned downstream

end

/-- The extracted `_text_kept_feedback` is the model's `textKeptFeedback`. -/
@[py_refines "logic.workflows.staged._text_kept_feedback"]
theorem text_kept_feedback_refines (ids : List String) :
    Py.«logic».«workflows».«staged».«_text_kept_feedback» ids =
      pure (String.ofList (AutoSE.Pipeline.Ledger.textKeptFeedback (ids.map String.toList))) := by
  unfold Py.«logic».«workflows».«staged».«_text_kept_feedback» AutoSE.Pipeline.Ledger.textKeptFeedback
  cases ids with
  | nil => rfl
  | cons a rest =>
    simp only [Py.bool_list, pure_bind, Py.truthy, List.isEmpty_cons, Bool.false_eq_true, ite_false,
      Py.Str.join_eq_intercalate,
      Bool.not_false, Bool.not_true, List.map_cons]
    congr 1
    apply String.ext
    simp [String.toList_intercalate, AutoSE.Pipeline.Ledger.textFixed,
      Py.«logic».«requirements».«REQUIREMENT_TEXT_FIXED»]

/-- DR-005.c6 on the extracted `_text_kept_feedback`: the stage's feedback notes "requirement text
is fixed by the plan" exactly when the downstream ledger gave some requirement other text. -/
@[dr_claim "DR-005.c6"]
theorem extracted_feedback_notes_text (ids : List String) :
    ∃ s, Py.«logic».«workflows».«staged».«_text_kept_feedback» ids = pure s ∧
      ("requirement text is fixed by the plan".toList <+: s.toList ↔ ids ≠ []) := by
  refine ⟨_, text_kept_feedback_refines ids, ?_⟩
  have := AutoSE.Pipeline.Ledger.feedback_notes_text (ids.map String.toList)
  simp only [AutoSE.Pipeline.Ledger.textFixed] at this
  simp only [String.toList_ofList]
  exact this.trans (by simp)

end AutoSE.DR.DR_005
