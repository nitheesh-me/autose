/-
DR-045 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`): the extracted
`never_restorable` gives what the model's `neverRestorable` gives (`AutoSEModel/Session/Journal.lean`).
-/
import AutoSEModel.Trace
import AutoSEModel.Session.Journal
import PyExtracted.Src.Logic.Common.Changes

namespace AutoSE.DR.DR_045

open AutoSE.Session.Journal (FileChange neverRestorable)

/-- The extracted `never_restorable` is the model's `neverRestorable`, on changes that agree on
`restorable`, `reason` and `edited_outside`. -/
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

end AutoSE.DR.DR_045
