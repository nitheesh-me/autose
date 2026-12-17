/-
DR-008: Stage-Isolated, Least-Privilege Tool Registries.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Tools.ReadOnly
import AutoSEModel.Tools.Scratch
import AutoSEModel.Tools.Stages

namespace AutoSE.DR.DR_008

/-- "Each agent instance (per stage, per tier) owns its own cloned tool registry rather than holding a reference to a shared global one." (DR-008.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Stages.registries_are_clones

/-- "Stage permissions are enforced in the handler code itself, not only implied by tool descriptions in the prompt" (DR-008.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Stages.permissions_in_handlers

/-- "A design/decision-record-producing stage may create or edit decision-record files only inside the recognized decision-records directory." (DR-008.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.ReadOnly.design_stage_writes_nothing

/-- "A planning/review stage is read-only." (DR-008.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.ReadOnly.planning_stage_read_only

/-- "An implementation stage may write/edit within the workspace, subject to existing workspace-escape checks." (DR-008.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Stages.execute_writes_within_workspace

/-- "A validation stage cannot change the work it is judging: it has no edit tool, and its one write tool, `write_file`, writes only inside `.autose-scratch/`" (DR-008.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Stages.validate_writes_only_scratch

/-- "a `.autose-scratch` that is a link is not the scratch directory: the validation stage writes nothing through it, and the cleanup when the stage ends removes neither the link nor what it points to." (DR-008.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Scratch.scratch_link_is_not_scratch

open AutoSE.Tools.Scratch in
/-- "A real `.autose-scratch` directory is still removed whole when the stage ends, whatever it
holds" (DR-008.c8). -/
@[dr_claim "DR-008.c8"]
theorem real_scratch_removed_whole (fs : Top) (h : lookup fs scratch = some .dir) :
    lookup (removeScratch fs) scratch = none := by
  have hl : scratchIsLink fs = false := by simp [scratchIsLink, h]
  simp only [removeScratch, hl, rmtree, h, Bool.false_eq_true, ↓reduceIte]
  have hdot : (scratch == ".") = false := by decide
  simp only [hdot, Bool.false_eq_true, ↓reduceIte]
  clear h hl
  induction fs with
  | nil => rfl
  | cons e rest ih =>
    obtain ⟨n, x⟩ := e
    by_cases hn : n = scratch
    · subst hn; simpa [List.filter] using ih
    · have : (n != scratch) = true := by simp [bne_iff_ne]; exact hn
      have hb : (n == scratch) = false := by simp; exact hn
      simp [List.filter, this, lookup, hb] at ih ⊢

def c8 : Prop := type_of% @real_scratch_removed_whole

open AutoSE.Tools.Scratch in
/-- "A link inside a real scratch directory is removed as a link; its target stays."
(DR-008.c9): removing a real scratch directory leaves every other entry of the workspace as it
was, so whatever a link in it pointed to is still there. -/
@[dr_claim "DR-008.c9"]
theorem link_target_stays (fs : Top) (_h : lookup fs scratch = some .dir) (n : String)
    (hn : n ≠ scratch) : lookup (removeScratch fs) n = lookup fs n :=
  scratch_link_is_not_scratch.1 fs n hn

def c9 : Prop := type_of% @link_target_stays

/-- DR-008 decides: each agent owns a cloned tool registry holding only what its stage may use,
enforced in the handlers: the design stage writes only decision records, planning and review
read only, implementation writes inside the workspace, and validation writes only its own
scratch scripts, never through a link. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9

/-- **DR-008**, the headline. -/
@[dr_claim "DR-008"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.Stages.registries_are_clones, @AutoSE.Tools.Stages.permissions_in_handlers, @AutoSE.Tools.ReadOnly.design_stage_writes_nothing, @AutoSE.Tools.ReadOnly.planning_stage_read_only, @AutoSE.Tools.Stages.execute_writes_within_workspace, @AutoSE.Tools.Stages.validate_writes_only_scratch, @AutoSE.Tools.Scratch.scratch_link_is_not_scratch, real_scratch_removed_whole, link_target_stays⟩

end AutoSE.DR.DR_008

