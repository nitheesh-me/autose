/-
DR-004 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import PyExtracted.Src.Logic.Common.Memory

namespace AutoSE.DR.DR_004

open Py Py.Effects

/-- DR-004.c3 on the extracted `RequestMemory.put`: an artifact over the scope's cap (the memory's
`_max_artifact_chars`) fails explicitly, with `ArtifactTooLargeError`, and leaves the world as it
was: nothing is stored. -/
@[dr_claim "DR-004.c3"]
theorem put_over_cap_raises (self : Value) (name content : String) (cap : Int) (w : World)
    (hg : Py.run (Py.getAttr self "_max_artifact_chars") w = some (.ok (.int cap), w))
    (hc : cap < content.length) :
    ∃ e, Py.run (Py.«logic».«common».«memory».«RequestMemory».«put» self name content) w =
      some (.error e, w) ∧ e.cls = "ArtifactTooLargeError" := by
  unfold Py.«logic».«common».«memory».«RequestMemory».«put»
  simp only [Py.len_string, run_bind, run_pure, hg, pure_bind]
  have hfv : Py.run (fromValue (Value.int cap) : M Int) w = some (.ok cap, w) := rfl
  have hd : decide ((content.length : Int) > cap) = true := by simpa using hc
  simp only [hfv, hd, ite_true, run_bind, hg, run_pure, Py.raise, run_throw]
  exact ⟨_, rfl, rfl⟩

end AutoSE.DR.DR_004
