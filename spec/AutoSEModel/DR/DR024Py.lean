/-
DR-024 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`): the reasons
`ChangeJournal` gives for a change it cannot keep, and `_past_file_cap`, are the model's
(`AutoSEModel/Session/Journal.lean`), in any world whose journal object holds the caps.
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Py.HeapLemmas
import PyExtracted.Src.Tui.App
import AutoSEModel.Session.Journal
import PyExtracted.Src.Logic.Common.Changes
open Py Py.Effects
namespace AutoSE.DR.DR_024
open AutoSE.Session.Journal

/-- `_past_file_cap_reason` is the model's `pastCapReason` of the journal's file cap. -/
theorem past_cap_reason_refines (self : Value) (n : Nat) (w : World)
    (hg : Py.run (Py.getAttr self "_max_tracked_files") w = some (.ok (.int n), w)) :
    Py.run (Py.«logic».«common».«changes».«ChangeJournal».«_past_file_cap_reason» self) w =
      some (.ok (pastCapReason n), w) := by
  unfold Py.«logic».«common».«changes».«ChangeJournal».«_past_file_cap_reason»
  simp only [run_bind, hg, run_pure]
  rfl

/-- `_too_large_reason`, at the default 2 MiB cap, is the model's `tooLargeReason`. -/
theorem too_large_reason_refines (self : Value) (w : World)
    (hg : Py.run (Py.getAttr self "_max_snapshot_bytes") w = some (.ok (.int (2 * 1024 * 1024)), w)) :
    Py.run (Py.«logic».«common».«changes».«ChangeJournal».«_too_large_reason» self) w =
      some (.ok tooLargeReason, w) := by
  unfold Py.«logic».«common».«changes».«ChangeJournal».«_too_large_reason»
  simp only [run_bind, hg, run_pure]
  rfl
/-- `_past_file_cap` is the model's `isPastCap`. -/
theorem past_file_cap_refines (self : Value) (j : Journal) (w : World)
    (hg : Py.run (Py.getAttr self "_max_tracked_files") w = some (.ok (.int j.maxFiles), w))
    (c : Py.«logic».«common».«changes».«FileChange») (m : FileChange)
    (h1 : c.restorable = m.restorable) (h2 : c.reason = m.reason) :
    Py.run (Py.«logic».«common».«changes».«ChangeJournal».«_past_file_cap» self c) w =
      some (.ok (isPastCap j m), w) := by
  unfold Py.«logic».«common».«changes».«ChangeJournal».«_past_file_cap» isPastCap
  rw [h1, h2]
  cases m.restorable
  · simp only [Bool.not_false, ite_true, run_bind, past_cap_reason_refines self j.maxFiles w hg,
      Py.eq_string, run_pure, Bool.true_and]
  · rfl

/-- DR-024.c12 on the extracted `ChangeJournal`: the reasons it marks a change not restorable with
are the model's (past the file cap: the cap named; too large: the 2048 KiB cap at the default 2
MiB), and the extracted `_past_file_cap` recognises exactly the changes the model's does. The
model proves a file past the cap is reported, not restorable, with that reason. -/
@[dr_claim "DR-024.c12"]
theorem extracted_cap_reasons (self : Value) (j : Journal) (w : World)
    (hf : Py.run (Py.getAttr self "_max_tracked_files") w = some (.ok (.int j.maxFiles), w))
    (hs : Py.run (Py.getAttr self "_max_snapshot_bytes") w = some (.ok (.int (2 * 1024 * 1024)), w)) :
    Py.run (Py.«logic».«common».«changes».«ChangeJournal».«_past_file_cap_reason» self) w =
      some (.ok (pastCapReason j.maxFiles), w) ∧
    Py.run (Py.«logic».«common».«changes».«ChangeJournal».«_too_large_reason» self) w =
      some (.ok tooLargeReason, w) ∧
    ∀ (c : Py.«logic».«common».«changes».«FileChange») (m : FileChange),
      c.restorable = m.restorable → c.reason = m.reason →
      Py.run (Py.«logic».«common».«changes».«ChangeJournal».«_past_file_cap» self c) w =
        some (.ok (isPastCap j m), w) :=
  ⟨past_cap_reason_refines self _ w hf, too_large_reason_refines self w hs,
    fun c m h1 h2 => past_file_cap_refines self j w hf c m h1 h2⟩

/-- `RevertReport.complete` is the model's `Report.complete`. -/
@[py_refines "logic.common.changes.RevertReport.complete"]
theorem complete_refines (r : Py.«logic».«common».«changes».«RevertReport») :
    Py.«logic».«common».«changes».«RevertReport».«complete» r =
      pure (Report.complete ⟨r.restored, r.skipped⟩) := by
  unfold Py.«logic».«common».«changes».«RevertReport».«complete» Report.complete
  cases r.restored <;> cases r.skipped <;> rfl

/-- DR-024.c8 on the extracted `RevertReport.complete`: a revert's report, as the extracted
property reads it, is complete exactly as the model's is, and the model's revert keeps only what it
could not restore (so a second attempt retries only those). -/
@[dr_claim "DR-024.c8"]
theorem extracted_partial_revert_report (j : Journal) (fs : FS) :
    Py.«logic».«common».«changes».«RevertReport».«complete»
        ⟨(revert j fs).1.restored, (revert j fs).1.skipped, [], none⟩ =
      pure (revert j fs).1.complete ∧
    (∀ c ∈ (revert j fs).2.2.changes, c.path ∈ (revert j fs).1.skipped.map Prod.fst) :=
  ⟨complete_refines _, (partial_revert_keeps_only_skipped j fs).2.2.2⟩

/-- DR-024.c17 on the extracted `abort_note`: when the aborted turn was kept, the TUI says `/undo`
can revert what it changed, and says it was not recorded only when it was not. -/
@[dr_claim "DR-024.c17"]
theorem extracted_abort_note (kept : Bool) :
    Py.«tui».«app».«abort_note» kept = pure (if kept then
      "  aborted — this turn was kept, so /undo can revert what it changed"
    else "  aborted — this turn was not recorded, so /undo cannot reach anything it changed") := by
  cases kept <;> rfl

section
open Py Py.Effects Py.Heap

abbrev FC := Py.«logic».«common».«changes».«FileChange»

/-- A `FileChange` cast back from its value is itself. -/
theorem fromValue_toValue_fc (fc : FC) : (fromValue (toValue fc) : M FC) = pure fc := by
  obtain ⟨_, before, after, _⟩ := fc
  cases before <;> cases after <;> rfl

/-- So is a dict of them by path. -/
theorem fromValue_toValue_dict_fc (d : Py.Dict String FC) :
    (fromValue (toValue d) : M (Py.Dict String FC)) = pure d := by
  obtain ⟨es⟩ := d
  have hd : ∀ es' : List (Value × Value), (fromValue (Value.dict es') : M (Py.Dict String FC)) =
      (do let l ← es'.mapM (fun kv => do pure ((← (fromValue kv.1 : M String)), (← (fromValue kv.2 : M FC))))
          pure ⟨l⟩) := fun _ => rfl
  show (fromValue (Value.dict (es.map fun (k, v) => (toValue k, toValue v))) : M (Py.Dict String FC)) = _
  rw [hd, mapM_map', mapM_pure_fun _ (fun x => x) (fun x => by
    obtain ⟨k, v⟩ := x
    show (do pure ((← (fromValue (toValue k) : M String)), (← (fromValue (toValue v) : M FC)))) = _
    rw [fromValue_toValue_fc]; rfl)]
  simp

/-- DR-024.c9 on the extracted `ChangeJournal.from_changes`: the journal that can revert a turn is
rebuilt from the record. When `from_changes` returns a journal, whatever its `__init__` and the
oracle did, the journal's `changes` are the recorded changes (by path, as `dict(...)` keeps them). -/
@[dr_claim "DR-024.c9"]
theorem from_changes_reconstructs (ws : Py.«logic».«common».«workspace».«Workspace») (cs : List FC)
    (kw : Py.Dict String Value) (w w' : World) (j : Value)
    (h : Py.run (Py.«logic».«common».«changes».«ChangeJournal».«from_changes» ws cs kw) w = some (.ok j, w')) :
    Py.run (Py.«logic».«common».«changes».«ChangeJournal».«changes» j) w' =
      some (.ok (Py.Dict.ofList (cs.map fun c => (c.path, c))).values, w') := by
  unfold Py.«logic».«common».«changes».«ChangeJournal».«from_changes» at h
  obtain ⟨w1, u, hs⟩ := bind_set_pure h
  unfold Py.«logic».«common».«changes».«ChangeJournal».«changes»
  simp only [run_bind, getAttr_after_setAttr hs, fromValue_toValue_dict_fc, run_pure]

end

end AutoSE.DR.DR_024
