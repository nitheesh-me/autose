/-
DR-045 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`): the extracted
`never_restorable` gives what the model's `neverRestorable` gives (`AutoSEModel/Session/Journal.lean`).
-/
import AutoSEModel.Trace
import AutoSEModel.Session.Journal
import PyExtracted.Src.Logic.Common.Changes
import PyExtracted.Src.Gui.Bridge
import AutoSEModel.Pipeline.Messages
import AutoSEModel.Py.Effects
import AutoSEModel.Py.StrLemmas
import AutoSEModel.Py.ValueLemmas

namespace AutoSE.DR.DR_045

open AutoSE.Session.Journal (FileChange neverRestorable)

/-- The extracted `never_restorable` is the model's `neverRestorable`, on changes that agree on
`restorable`, `reason` and `edited_outside`. -/
@[py_refines "logic.common.changes.never_restorable"]
theorem never_restorable_refines (c : Py.«logic».«common».«changes».«FileChange») (m : FileChange)
    (h1 : c.restorable = m.restorable) (h2 : c.reason = m.reason)
    (h3 : c.edited_outside = m.editedOutside) :
    Py.«logic».«common».«changes».«never_restorable» c = pure (neverRestorable m) := by
  unfold Py.«logic».«common».«changes».«never_restorable» neverRestorable
  rw [h1, h2, h3]
  cases m.restorable <;> cases m.editedOutside <;>
    by_cases hr : m.reason = "" <;>
    simp [hr, Py.truthy, AutoSE.Session.Journal.defaultTooLarge,
      AutoSE.Session.Journal.changedDuringRun, Py.«logic».«common».«changes».«CHANGED_DURING_RUN»] <;> rfl

/-- DR-045.c22 on the extracted `never_restorable`: a change undo can never put back always comes
with a reason, never an empty one (the words the message gives for it), and it is `none` exactly
for a change kept and not edited outside the file tools. -/
@[dr_claim "DR-045.c22"]
theorem extracted_never_restorable_says_why (c : Py.«logic».«common».«changes».«FileChange») :
    ∃ r, Py.«logic».«common».«changes».«never_restorable» c = pure r ∧
      (r = none ↔ c.restorable = true ∧ c.edited_outside = false) ∧ ∀ w, r = some w → w ≠ "" := by
  obtain ⟨p, b, a, t, ro, re, eo, bp, ap⟩ := c
  refine ⟨_, never_restorable_refines _
    ⟨default, default, default, ro, re, eo, default, default⟩ rfl rfl rfl, ?_, ?_⟩ <;>
    unfold neverRestorable <;> cases ro <;> cases eo <;> by_cases hr : re = "" <;>
    simp [hr, AutoSE.Session.Journal.defaultTooLarge, AutoSE.Session.Journal.changedDuringRun]

open AutoSE.Pipeline.Messages
open Py Py.Effects

/-- The extracted change as the model sees it: what `never_restorable` and the review text read. -/
def toModel (c : Py.«logic».«common».«changes».«FileChange») : FileChange :=
  ⟨c.path, default, default, c.restorable, c.reason, c.edited_outside, default, default⟩

/-- `never_restorable` on an extracted change, through the model. -/
theorem nr (c : Py.«logic».«common».«changes».«FileChange») :
    Py.«logic».«common».«changes».«never_restorable» c = pure (neverRestorable (toModel c)) :=
  never_restorable_refines c _ rfl rfl rfl

@[py_refines "gui.bridge.dashboard_review_changes"]
theorem dashboard_refines (cs : List Py.«logic».«common».«changes».«FileChange») :
    Py.«gui».«bridge».«dashboard_review_changes» cs = pure (dashboardReview (cs.map toModel)).render := by
  unfold Py.«gui».«bridge».«dashboard_review_changes»
  simp only [nr, pure_bind, map_pure, Py.anyM_pure]
  rw [mapM_pure_fun _ _ (fun _ => rfl)]
  simp only [map_pure, pure_bind, Py.bool_list]
  unfold dashboardReview
  simp only [List.any_map, Function.comp_def, Py.truthy_toValue_bool]
  split
  · simp_all [DashReview.render, seeDiffAndUndo, toModel]
  simp only [toModel]
  split
  · simp_all [DashReview.render, seeDiff, toModel]
  rename_i h1 h2
  have h2' : (cs.any fun x => x.restorable) = false := by simpa using h2
  simp only [h2', Bool.false_eq_true, ite_false]
  cases cs with
  | nil => rfl
  | cons x r =>
    have hs : ∀ c ∈ x :: r, ∃ w, neverRestorable (toModel c) = some w := by
      intro c hc
      have : (neverRestorable (toModel c)).isNone = false := by
        cases e : (neverRestorable (toModel c)).isNone
        · rfl
        · exact absurd (List.any_eq_true.mpr ⟨c, hc, e⟩) h1
      cases e : neverRestorable (toModel c) with
      | none => rw [e] at this; cases this
      | some w => exact ⟨w, rfl⟩
    have hm : ((x :: r).map fun c => [c.path ++ ": " ++ Py.PyStr.str (neverRestorable (toModel c))]).flatten =
        (((x :: r).map toModel).map fun c => (c.path, (neverRestorable c).getD "")).map
          (fun (p, w) => p ++ ": " ++ w) := by
      rw [flatten_singletons, List.map_map, List.map_map]
      apply List.map_congr_left
      intro c hc
      obtain ⟨w, hw⟩ := hs c hc
      simp only [Function.comp_apply]
      rw [hw]; rfl
    simp only [toModel] at hm
    rw [hm]
    simp only [Py.Str.join_eq_intercalate, List.map_map, List.map_cons, List.isEmpty_cons,
      Bool.false_eq_true, ite_false, DashReview.render, noCopyHead]
    rfl
/-- DR-045.c21 on the extracted `dashboard_review_changes`: its text is the model's, and it names
"Undo these changes" exactly when the extracted `never_restorable` says undo could put back one
of the changes; the stopped run is then the one `_turn_to_undo` picks. -/
@[dr_claim "DR-045.c21"]
theorem extracted_undo_named_only_when_restorable
    (cs : List Py.«logic».«common».«changes».«FileChange») (earlier : List Session.Journal.TurnR) :
    Py.«gui».«bridge».«dashboard_review_changes» cs =
      pure (dashboardReview (cs.map toModel)).render ∧
    (Control.undoTheseChanges ∈ (dashboardReview (cs.map toModel)).controls ↔
      ∃ c ∈ cs, Py.«logic».«common».«changes».«never_restorable» c = pure none) ∧
    ((∃ c ∈ cs, Py.«logic».«common».«changes».«never_restorable» c = pure none) →
      Session.Journal.turnToUndo (earlier ++ [{ changes := cs.map toModel }]) = some earlier.length) := by
  have key : (∃ c ∈ cs, Py.«logic».«common».«changes».«never_restorable» c = pure none) ↔
      ∃ c ∈ cs.map toModel, neverRestorable c = none := by
    simp only [List.mem_map]
    constructor
    · rintro ⟨c, hc, h⟩; rw [nr] at h; exact ⟨_, ⟨c, hc, rfl⟩, pure_inj h⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, h⟩; exact ⟨c, hc, by rw [nr, h]⟩
  obtain ⟨h1, h2⟩ := undo_named_only_when_restorable (cs.map toModel) earlier
  exact ⟨dashboard_refines cs, h1.trans key.symm, fun h => h2 (key.mp h)⟩

/-- DR-045.c22 on the extracted `dashboard_review_changes`: when AutoSE kept no copy of any
change, its text names no control and gives each file with the reason the extracted
`never_restorable` gives, never an empty one. -/
@[dr_claim "DR-045.c22"]
theorem extracted_no_copy_names_no_control (cs : List Py.«logic».«common».«changes».«FileChange»)
    (hne : cs ≠ []) (h : ∀ c ∈ cs, c.restorable = false) :
    Py.«gui».«bridge».«dashboard_review_changes» cs =
      pure (DashReview.noCopy (cs.map fun c => (c.path, (neverRestorable (toModel c)).getD ""))).render ∧
    (DashReview.noCopy (cs.map fun c => (c.path, (neverRestorable (toModel c)).getD ""))).controls = [] ∧
    ∀ c ∈ cs, ∃ w, Py.«logic».«common».«changes».«never_restorable» c = pure (some w) ∧ w ≠ "" := by
  obtain ⟨h1, -, -⟩ := no_copy_names_no_control (cs.map toModel) (by simpa using hne)
    (by simp only [List.mem_map]; rintro _ ⟨c, hc, rfl⟩; exact h c hc)
  refine ⟨by rw [dashboard_refines, h1, List.map_map]; rfl, rfl, fun c hc => ?_⟩
  obtain ⟨r, hr, hn, hw⟩ := extracted_never_restorable_says_why c
  cases r with
  | none => exact absurd (hn.mp rfl).1 (by simp [h c hc])
  | some w => exact ⟨w, hr, hw w rfl⟩

end AutoSE.DR.DR_045
