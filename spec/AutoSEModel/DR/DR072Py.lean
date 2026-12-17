/-
DR-072 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`), with the
heap lemmas of `AutoSEModel/Py/HeapLemmas.lean`.
-/
import AutoSEModel.Trace
import AutoSEModel.Py.HeapLemmas
import PyExtracted.Src.Logic.Common.Memory

namespace AutoSE.DR.DR_072

open Py Py.Effects Py.Heap

/-- After `note_write` returned, the memory's `_commands` is the empty list. -/
theorem note_write_sets (self : Value) (w w' : World) (u : Unit)
    (h : Py.run (Py.«logic».«common».«memory».«RequestMemory».«note_write» self) w = some (.ok u, w')) :
    Py.run (Py.getAttr self "_commands") w' = some (.ok (.list []), w') := by
  unfold Py.«logic».«common».«memory».«RequestMemory».«note_write» at h
  obtain ⟨_, w1, h1, h2⟩ := run_bind_ok h
  obtain ⟨v4, w2, h3, h4⟩ := run_bind_ok h1
  obtain ⟨v3, w3, h5, h6⟩ := run_bind_ok h3
  obtain ⟨v2, w4, h7, h8⟩ := run_bind_ok h5
  rw [run_pure] at h8 h6
  cases h8; cases h6
  rw [run_pure] at h2; cases h2
  exact getAttr_after_setAttr h4

/-- `commands_since_change` when `_commands` is the empty list. -/
theorem commands_of (self : Value) (w : World)
    (h : Py.run (Py.getAttr self "_commands") w = some (.ok (.list []), w)) :
    Py.run (Py.«logic».«common».«memory».«RequestMemory».«commands_since_change» self) w =
      some (.ok [], w) := by
  unfold Py.«logic».«common».«memory».«RequestMemory».«commands_since_change»
  simp only [run_bind, h]
  rfl

/-- DR-072.c3 on the extracted `RequestMemory.note_write` and `note_file_changed`: an accepted write
(either way the memory hears of it) clears the commands kept since the last change, whatever the
heap held; a write records its file in `_files_changed`, which does not bring them back. -/
@[dr_claim "DR-072.c3"]
theorem note_file_changed_clears (self : Value) (path : String) (w w' : World) (u : Unit)
    (h : Py.run (Py.«logic».«common».«memory».«RequestMemory».«note_file_changed» self path) w =
      some (.ok u, w')) :
    Py.run (Py.«logic».«common».«memory».«RequestMemory».«commands_since_change» self) w' =
      some (.ok [], w') := by
  unfold Py.«logic».«common».«memory».«RequestMemory».«note_file_changed» at h
  obtain ⟨_, w1, h1, h2⟩ := run_bind_ok h
  have hc := note_write_sets self w w1 _ h1
  obtain ⟨d, w2, h3, h4⟩ := run_bind_ok h2
  have hcond : HeapStill (do
      let v2 ← (do let v1 ← Py.getAttr self "_files_changed"; (fromValue v1 : M (List String)))
      pure (!(v2.contains path))) :=
    heapStill_bind (heapStill_bind (heapStill_getAttr _ _) fun _ => heapStill_fromValue_list_string _)
      fun _ => heapStill_pure _
  have hc2 := getAttr_stable hcond h3 hc
  apply commands_of
  split at h4
  · obtain ⟨_, w5, h5, h6⟩ := run_bind_ok h4
    rw [run_pure] at h6; cases h6
    obtain ⟨v6, w7, h7, h8⟩ := run_bind_ok h5
    have hs : HeapStill (do
        let v5 ← (do let v4 ← (do let v3 ← Py.getAttr self "_files_changed"; (fromValue v3 : M (List String)))
                     pure (v4 ++ [path]))
        pure (toValue v5)) :=
      heapStill_bind (heapStill_bind (heapStill_bind (heapStill_getAttr _ _) fun _ =>
        heapStill_fromValue_list_string _) fun _ => heapStill_pure _) fun _ => heapStill_pure _
    exact getAttr_after_setAttr_other h8 (by decide) (getAttr_stable hs h7 hc2)
  · rw [run_pure] at h4; cases h4; exact hc2

end AutoSE.DR.DR_072
