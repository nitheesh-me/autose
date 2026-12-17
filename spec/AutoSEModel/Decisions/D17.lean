/-
Discussion #17 (https://github.com/nitheesh-me/autose/discussions/17): Decision Records that
contradict a later DR or the code (19 pairs).

One section per pair. In each, `earlierN` is what the earlier text says and `laterN` what the
later DR or the code says, both stated over the model of today's code; `pairN` proves that
today's code violates `earlierN` and satisfies `laterN`, and `conflictN` that the two cannot
both hold. Pairs 3, 4, 8 and 11 have their own discussions and files (`D137`, `D144`, `D140`
rows 5 and 3); their sections here point at those.

Pairs 5, 6, 7, 16 and 19 are left as text: they are wording questions about the approval and
child-environment rules, and this file states no propositions for them.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Tier
import AutoSEModel.Tools.Stages
import AutoSEModel.Session.Store
import AutoSEModel.Dashboard.Queue
import AutoSEModel.Session.Journal
import AutoSEModel.Providers.StreamSetting
import AutoSEModel.Context.Window
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Ledger
import AutoSEModel.Decisions.D137
import AutoSEModel.Decisions.D140
import AutoSEModel.Decisions.D144

namespace AutoSE.Decisions.D17

/-! ### Pair 1: DR-003.c3 against DR-049 -/

/-- DR-003: the ratchet is "never down, for the lifetime of the session", whatever the event. -/
def earlier1 : Prop := ∀ (c : Tier) e, c ≤ stepTier c e

/-- DR-049: "a person's chosen tier is used as chosen", lower too. -/
def later1 : Prop := ∀ c t : Tier, stepTier c (.chosen (.known t)) = t

theorem pair1 : ¬ earlier1 ∧ later1 := by
  refine ⟨fun h => ?_, fun c t => rfl⟩
  have := h .forge (.chosen (.known .spark)); revert this; decide

theorem conflict1 : earlier1 → later1 → False := by
  intro h hl; have := h .forge (.chosen (.known .spark)); rw [hl] at this; revert this; decide

/-! ### Pair 2: DR-008.c6 against Validate's scratch-guarded `write_file` (#16) -/

/-! Settled since 9c3a7b9: DR-008 now says Validate's `write_file` writes only inside
`.autose-scratch/` (DR-008.c6 is proved by `validate_writes_only_scratch`). `earlier2` is the
sentence as it was. -/

open AutoSE.Tools.Stages in
/-- DR-008 before 9c3a7b9: Validate "has no write/edit tool in its schema at all". -/
def earlier2 : Prop := "write_file" ∉ (stage "validate").tools

open AutoSE.Tools.Stages in
/-- The code: Validate has `write_file`, guarded to `.autose-scratch/`. -/
def later2 : Prop :=
  "write_file" ∈ (stage "validate").guarded ∧
    validateWriteAllowed (some [".autose-scratch", "check.py"]) = true ∧
    validateWriteAllowed (some ["src", "app.py"]) = false

theorem pair2 : ¬ earlier2 ∧ later2 := by unfold earlier2 later2; decide

theorem conflict2 : earlier2 → later2 → False := fun h _ => pair2.1 h

/-! ### Pair 3: DR-017.c12 against `_resolve_target` and DR-032 (#3): see `D137` -/

theorem pair3 : ¬ D137.optionA resolveTarget ∧ D137.optionB resolveTarget :=
  ⟨D137.current_code_violates_A, D137.current_code_satisfies_B⟩

/-! ### Pair 4: DR-009.c2 against `WorkflowBounds` (#8): see `D144` -/

/-- Resolved by #8 (decision A): the code now meets DR-009.c2. -/
theorem pair4 : D144.optionA (Staged.run Staged.craft) ∧ ¬ D144.optionB (Staged.run Staged.craft) :=
  ⟨D144.current_code_satisfies_A, D144.current_code_violates_B⟩

/-! ### Pair 8: DR-014 against DR-019: see `D140`, row 5 -/

theorem pair8 : ¬ D140.old5 ∧ D140.new5 := D140.row5

/-! ### Pair 9: DR-026.c8 / DR-037 against DR-055 -/

open AutoSE.Session.Store in
/-- DR-026.c8 / DR-037: no tool transcript and no stored steps. -/
def earlier9 : Prop := "trace" ∉ storedTurnKeys

open AutoSE.Session.Store in
/-- DR-055: a turn is stored with its bounded `RunTrace`, still with no transcript. -/
def later9 : Prop := "trace" ∈ storedTurnKeys ∧ "transcript" ∉ storedTurnKeys

theorem pair9 : ¬ earlier9 ∧ later9 := by unfold earlier9 later9; decide +kernel

theorem conflict9 : earlier9 → later9 → False := fun h hl => h hl.1

/-! ### Pair 10: DR-029 / DR-031 against DR-042 -/

open AutoSE.Dashboard.Queue in
/-- A busy session's answer to a second prompt, queued or not. -/
def secondPrompt (queue : Bool) : Submitted := (submit { running := true } "again" "" queue false 1).1

open AutoSE.Dashboard.Queue in
/-- DR-029 / DR-031: a second prompt to a busy session gets 409; queueing is rejected. -/
def earlier10 : Prop := ∀ q, secondPrompt q = .conflict

open AutoSE.Dashboard.Queue in
/-- DR-042: a second prompt sent to the queue is queued per session. -/
def later10 : Prop := secondPrompt true = .queued ∧ secondPrompt false = .conflict

theorem pair10 : ¬ earlier10 ∧ later10 := by
  refine ⟨fun h => ?_, by unfold later10 secondPrompt; decide⟩
  have := h true; revert this; unfold secondPrompt; decide

theorem conflict10 : earlier10 → later10 → False := by
  intro h hl; have := h true; rw [hl.1] at this; cases this

/-! ### Pair 11: DR-036 against DR-059: see `D140`, row 3 -/

theorem pair11 : ¬ D140.old3 ∧ D140.new3 := D140.row3

/-! ### Pair 12: DR-024.c11 / DR-040 against DR-061 -/

open AutoSE.Session.Journal in
/-- Two runs, each changing a different file; both files still hold what their run wrote. -/
def twoRuns : List TurnR :=
  [{ changes := [{ path := "a.py", before := some [0], after := some [1] }] },
   { changes := [{ path := "b.py", before := some [0], after := some [2] }] }]

open AutoSE.Session.Journal in
def disk : FS := fun p => if p == "a.py" then some [1] else if p == "b.py" then some [2] else none

open AutoSE.Session.Journal in
def restoredB : UndoFile → Bool
  | .restored .. => true
  | _ => false

open AutoSE.Session.Journal in
/-- DR-024.c11 / DR-040: undo reverts only the latest writing run, so nothing in the first of
two runs can be put back while the second still stands. -/
def earlier12 : Prop := restoredB (undoFile twoRuns 0 "a.py" disk) = false

open AutoSE.Session.Journal in
/-- DR-061: `Session.undo_file` undoes one file of any run. -/
def later12 : Prop := restoredB (undoFile twoRuns 0 "a.py" disk) = true

theorem pair12 : ¬ earlier12 ∧ later12 := by
  unfold earlier12 later12 twoRuns disk; decide +kernel

theorem conflict12 : earlier12 → later12 → False := by
  intro h hl; unfold earlier12 at h; unfold later12 at hl; rw [h] at hl; cases hl

/-! ### Pair 13: DR-006 / DR-015 against DR-035 -/

open AutoSE.SmallModels in
/-- DR-006 / DR-015: inference goes through the OpenAI-compatible API for every provider. -/
def earlier13 : Prop := ∀ p ∈ providerModels, p.2 = "OpenAICompatibleChatModel"

open AutoSE.SmallModels in
/-- DR-035: Ollama runs on its native `/api/chat` (`OllamaChatModel`). -/
def later13 : Prop := providerModels.lookup "ollama" = some "OllamaChatModel"

theorem pair13 : ¬ earlier13 ∧ later13 := by unfold earlier13 later13; decide +kernel

theorem conflict13 : earlier13 → later13 → False := by
  intro h hl
  have hm : ("ollama", "OllamaChatModel") ∈ AutoSE.SmallModels.providerModels := by decide +kernel
  have := h _ hm; exact absurd this (by decide)

/-! ### Pair 14: DR-034 against DR-035 -/

open AutoSE.Context.Advice AutoSE.Context.Window in
/-- An Ollama model served at 4,096 tokens that supports 262,144, nobody having chosen a
window. -/
def adopted : Option Nat :=
  (adopt (serves "ollama") none (some { served := some 4096, maximum := some 262144 }) none).1

/-- DR-034: "AutoSE advises; the user decides": with no choice made, the window stays. -/
def earlier14 : Prop := adopted = some 4096

/-- DR-035: AutoSE chooses a 32k window. -/
def later14 : Prop := adopted = some 32768

theorem pair14 : ¬ earlier14 ∧ later14 := by unfold earlier14 later14 adopted; decide +kernel

theorem conflict14 : earlier14 → later14 → False := by
  intro h hl; unfold earlier14 at h; unfold later14 at hl; rw [h] at hl; cases hl

/-! ### Pair 15: DR-021.c5 against DR-030 -/

open AutoSE.Pipeline.Facts in
/-- craft's `max_tool_rounds` default. -/
def craftRounds : Option Int :=
  countLimit (some (lookupD ((tierBoundsDefaults.lookup "craft").getD []) "max_tool_rounds"))

/-- DR-021.c5: per-tier defaults (craft: 30 rounds) "and every default is unchanged". -/
def earlier15 : Prop := craftRounds = some 30

/-- DR-030: every cap is unlimited by default. -/
def later15 : Prop := craftRounds = none

theorem pair15 : ¬ earlier15 ∧ later15 := by unfold earlier15 later15 craftRounds; decide +kernel

theorem conflict15 : earlier15 → later15 → False := by
  intro h hl; unfold earlier15 at h; unfold later15 at hl; rw [h] at hl; cases hl

/-! ### Pair 17: DR-005 against DR-017 -/

open AutoSE.Pipeline.Ledger in
/-- DR-005: a formatting slip fails the stage: a status in the wrong case is not read. -/
def earlier17 : Prop := canon validateStatuses "VERIFIED".toList = none

open AutoSE.Pipeline.Ledger in
/-- DR-017: presentation variance is tolerated: any case reads as the canonical status. -/
def later17 : Prop := canon validateStatuses "VERIFIED".toList = some "Verified".toList

theorem pair17 : ¬ earlier17 ∧ later17 := by unfold earlier17 later17; decide +kernel

theorem conflict17 : earlier17 → later17 → False := by
  intro h hl; unfold earlier17 at h; unfold later17 at hl; rw [h] at hl; cases hl

/-! ### Pair 18: DR-005 against DR-072 -/

/-- A small explicit abstraction: a verdict gate given whether Validate ran a check of its own
and the statuses it reported. Today's gate (`derive_verdict`) does not take the first input. -/
abbrev Gate := Bool → List Req → Bool

def todayGate : Gate := fun _ rs => (deriveVerdict (some (true, [])) rs).passed

def verifiedR1 : List Req := [⟨"R1", "parse dates", .verified⟩]

/-- DR-005: Validate marks Verified only what it confirmed itself: a pass with no check of its
own does not stand. -/
def earlier18 (g : Gate) : Prop := g false verifiedR1 = false

/-- DR-072: Validate may mark Verified from diff or test output AutoSE put in its input, so a
pass with no check of its own can stand. -/
def later18 (g : Gate) : Prop := g false verifiedR1 = true

theorem pair18 : ¬ earlier18 todayGate ∧ later18 todayGate := by
  unfold earlier18 later18 todayGate verifiedR1; decide +kernel

theorem conflict18 (g : Gate) : earlier18 g → later18 g → False := by
  intro h hl; unfold earlier18 at h; unfold later18 at hl; rw [h] at hl; cases hl

end AutoSE.Decisions.D17
