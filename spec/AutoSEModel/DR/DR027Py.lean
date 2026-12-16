/-
DR-027 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.ValueLemmas
import AutoSEModel.Py.HeapLemmas
import PyExtracted.Src.Logic.Common.Approval
import PyExtracted.Src.Tui.Headless

namespace AutoSE.DR.DR_027

/-- DR-027.c2 on the extracted `_event`: "Events pass through as data rather than being
interpreted." Each `event` line carries the event's type, message, data and timestamp as they
are: nothing is dropped, renamed or worded. -/
@[dr_claim "DR-027.c2"]
theorem extracted_event_passes_through (e : Py.«logic».«common».«events».«Event») :
    Py.«tui».«headless».«_event» e = pure (Py.Dict.ofList
      [("type", Py.toValue "event"), ("event", Py.toValue e.«type»),
       ("message", Py.toValue e.«message»),
       ("data", Py.toValue (Py.Dict.ofList (e.«data».entries.map fun (k, v) => (Py.Value.str k, v)))),
       ("timestamp", Py.toValue e.«timestamp»)]) := by
  simp [Py.«tui».«headless».«_event», Py.fromValue_toValue_dict]

section
open Py Py.Effects Py.Heap

/-- DR-027.c5 on the extracted `AutoApproveGate`: the unattended opt-out is attributed. A gate is
made only with a non-blank identity, and that identity (stripped) is what the gate then reports as
having authorised its approvals. -/
@[dr_claim "DR-027.c5"]
theorem gate_records_identity (self : Value) (who : String) (w w' : World) (u : Unit)
    (h : Py.run (Py.«logic».«common».«approval».«AutoApproveGate».«__init__» self who) w = some (.ok u, w')) :
    Py.Str.strip who ≠ "" ∧
    Py.run (Py.«logic».«common».«approval».«AutoApproveGate».«authorized_by» self) w' =
      some (.ok (Py.Str.strip who), w') := by
  unfold Py.«logic».«common».«approval».«AutoApproveGate».«__init__» at h
  simp only [Py.bool_string, pure_bind] at h
  by_cases hw : Py.truthy who = true
  · by_cases hs : Py.truthy (Py.Str.strip who) = true
    · simp only [hw, hs, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind] at h
      obtain ⟨_, w1, h1, h2⟩ := run_bind_ok h
      rw [run_pure] at h2; cases h2
      refine ⟨fun he => by simp [he, Py.truthy, Truthy.truthy] at hs, ?_⟩
      unfold Py.«logic».«common».«approval».«AutoApproveGate».«authorized_by»
      simp only [run_bind, getAttr_after_setAttr h1]
      rfl
    · simp [hw, hs, Py.raise, run_bind, run_throw] at h
  · simp [hw, Py.raise, run_bind, run_throw] at h

end

end AutoSE.DR.DR_027
