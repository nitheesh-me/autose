/-
DR-047 rules restated on the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Automation

namespace AutoSE.DR.DR_047

/-- DR-047.c5 on the extracted `OnChange.fires`: `change` fires exactly when the output's digest
differs from the previous check's. -/
@[dr_claim "DR-047.c5"]
theorem extracted_change_fires (self : Py.Value) (p c : Py.«logic».«automation».«Observation») :
    Py.«logic».«automation».«OnChange».«fires» self p c = pure (p.«digest» != c.«digest») := by
  simp [Py.«logic».«automation».«OnChange».«fires», bne]

/-- DR-047.c6 on the extracted `OnFailure.fires`: `failure` fires on a non-zero exit after a
success or with changed output, and a failure that persists unchanged does not fire. -/
@[dr_claim "DR-047.c6"]
theorem extracted_failure_fires (self : Py.Value) (p c : Py.«logic».«automation».«Observation») :
    Py.«logic».«automation».«OnFailure».«fires» self p c =
      pure (if c.«exit_code» = 0 then false else p.«exit_code» == 0 || p.«digest» != c.«digest») ∧
    (p.«exit_code» ≠ 0 → Py.«logic».«automation».«OnFailure».«fires» self p p = pure false) := by
  refine ⟨?_, fun h => ?_⟩
  · unfold Py.«logic».«automation».«OnFailure».«fires»
    by_cases h : c.«exit_code» = 0
    · simp [h]
    · by_cases h2 : p.«exit_code» = 0
      · simp [h, h2]
      · have hb2 : (p.«exit_code» == 0) = false := by simpa using h2
        simp [h, h2, hb2, bne]
  · have hb : (p.«exit_code» == 0) = false := by simpa using h
    simp [Py.«logic».«automation».«OnFailure».«fires», h, hb]

end AutoSE.DR.DR_047
