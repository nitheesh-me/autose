/-
DR-024 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`): the reasons
`ChangeJournal` gives for a change it cannot keep, and `_past_file_cap`, are the model's
(`AutoSEModel/Session/Journal.lean`), in any world whose journal object holds the caps.
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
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

end AutoSE.DR.DR_024
