/-
Decision #140 (https://github.com/nitheesh-me/autose/discussions/140, issue #60, #17 pairs 8
and 11): approve new wording for six stale Decision Record sentences?

The two options (A: approve all six; B: approve with changes) are about text, so the
propositions here are per sentence: `oldN` is what the sentence says now, `newN` what the
proposed wording says, both stated over the model of today's code. For each row today's code
violates `oldN` and satisfies `newN`. Rows 2 and 4 also have a code alternative; that
alternative is exactly `old2` / `old4` made true by changing the code.

Rows 1 and 5 are stated on the issue's inputs (a small explicit abstraction): the proposed
wording is about which windows warn and how a silent stream round ends, and these inputs are
the cases where old and new disagree.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Context.Facts
import AutoSEModel.Providers.Credentials
import AutoSEModel.Dashboard.Facts
import AutoSEModel.AgentLoop.Stream
import AutoSEModel.Pipeline.Review

namespace AutoSE.Decisions.D140

open AutoSE.Context.Advice in
/-- A 32,768-token window on a 262,144-token Ollama model (capped on purpose, clears the bar). -/
def capped32k : MInfo := { served := some 32768, maximum := some 262144 }

open AutoSE.Context.Advice in
/-- A 16,384-token window on the same model (too small for AutoSE: a `warning` verdict). -/
def capped16k : MInfo := { served := some 16384, maximum := some 262144 }

/-! ### Row 1: DR-022.c4 -/

open AutoSE.Context.Advice in
/-- Now: "When `max_context_length` exceeds `context_length`, session setup emits a warning". -/
def old1 : Prop :=
  isContextCapped capped32k = true → capabilityWarnings (some capped32k) "ollama" true minUsableTokens ≠ []

open AutoSE.Context.Advice in
/-- Proposed: a warning only when the window is too small for AutoSE (DR-034); a deliberate cap
that clears the bar gets none. -/
def new1 : Prop :=
  capabilityWarnings (some capped32k) "ollama" true minUsableTokens = [] ∧
    capabilityWarnings (some capped16k) "ollama" true minUsableTokens ≠ []

/-! ### Row 2: DR-035.c4 -/

open AutoSE.Context.Facts in
/-- Now: "`adopt_context_window()` is the one place a session's window is decided." This is
also the code alternative (route the match through `adopt_context_window`). -/
def old2 : Prop := windowSites = ["logic.session.adopt_context_window"]

open AutoSE.Context.Facts in
/-- Proposed: `adopt_context_window()` decides it at the start, and
`Session.match_loaded_window` may later adopt the loaded window (DR-059). -/
def new2 : Prop :=
  "logic.session.adopt_context_window" ∈ windowSites ∧
    "logic.session.Session.match_loaded_window" ∈ windowSites ∧ windowSites.length = 2

/-! ### Row 3: DR-036.c14 (#17 pair 11) -/

open AutoSE.Providers.Credentials in
/-- Now: "The round trip is `yaml.safe_load`/`safe_dump`, so comments in that file are lost." -/
def old3 : Prop := ∀ a b, commentsKept a b = false

open AutoSE.Providers.Credentials in
/-- Proposed: keys are edited in place and comments kept; a file the line editor cannot vouch
for is rewritten whole and loses them. -/
def new3 : Prop := commentsKept true true = true ∧ ∀ b, commentsKept false b = false

/-! ### Row 4: DR-062.c9 -/

open AutoSE.Dashboard.Facts in
/-- Now: "the manager is injected by the executor". This is also the code alternative (move
the injection into `ToolExecutor._invoke`). -/
def old4 : Prop := "processes" ∈ invokeInjects

open AutoSE.Dashboard.Facts in
/-- Proposed: the stage's tool binding supplies the manager, and the executor drops a
model-supplied `processes` as it drops `workspace`. -/
def new4 : Prop := "processes" ∉ invokeInjects ∧ "processes" ∈ reservedArguments

/-! ### Row 5: DR-014.c4 (#17 pair 8) -/

open AutoSE.AgentLoop in
/-- The loop on a stream that keeps ending with no terminal chunk. -/
def emptyStreamRun : End × St :=
  iterate { stream := true } (List.replicate 3 (.ok (streamRound []).2.2)) {}

open AutoSE.AgentLoop in
/-- Now: "the loop treats it as an answered turn with no content rather than retrying". -/
def old5 : Prop := emptyStreamRun.1 = .result ⟨"", .answered⟩ ∧ emptyStreamRun.2.requests.length = 1

open AutoSE.AgentLoop in
/-- Proposed: the stream is not re-sent, the loop treats it like any silent turn: DR-019 nudges
the model (twice by default), and the call ends `empty_answer`. -/
def new5 : Prop :=
  emptyStreamRun.1 = .result ⟨"", .emptyAnswer⟩ ∧ emptyStreamRun.2.requests.length = 3

/-! ### Row 6: DR-003.c7 -/

open AutoSE.Staged AutoSE.Pipeline.Runner in
/-- Craft (with Validate) after `k` rejected Execute/Validate rounds, under bounds `b`. -/
def rejected (b : Bounds) (k : Nat) : Outcome :=
  (run craft b (({} : Obs) :: (List.replicate k failRound).flatten) {}).1

open AutoSE.Staged in
/-- Now: loopbacks are "bounded by an attempt cap and time budget": by default, some number of
rejected rounds stops the run. -/
def old6 : Prop := ∃ k, rejected {} k = .attemptsExhausted ∨ rejected {} k = .timeBudgetExhausted

open AutoSE.Staged in
/-- Proposed: bounded "when they are set; both are off by default (DR-030)". With no bound the
run goes on after any number of rejections; with a cap of 1 it stops (at the second rejection,
since #8: the cap counts send-backs). -/
def new6 : Prop :=
  (∀ k, rejected {} k = .outOfOracle) ∧
    (run craft { cap := some 1 } (List.replicate 5 {}) {}).1 = .attemptsExhausted

/-! ### Today's code -/

theorem row1 : ¬ old1 ∧ new1 := by unfold old1 new1 capped32k capped16k; decide

theorem row2 : ¬ old2 ∧ new2 := by unfold old2 new2; decide

theorem row3 : ¬ old3 ∧ new3 := by
  unfold old3 new3
  exact ⟨fun h => by have := h true true; simp [AutoSE.Providers.Credentials.commentsKept] at this,
    by simp [AutoSE.Providers.Credentials.commentsKept]⟩

theorem row4 : ¬ old4 ∧ new4 := by unfold old4 new4; decide

theorem row5 : ¬ old5 ∧ new5 := by unfold old5 new5 emptyStreamRun; decide +kernel

theorem row6 : ¬ old6 ∧ new6 := by
  have hk : ∀ k, rejected {} k = .outOfOracle := fun k =>
    (AutoSE.Pipeline.Runner.default_loopbacks_unbounded_before k).1
  refine ⟨fun ⟨k, h⟩ => ?_, hk, by decide +kernel⟩
  rw [hk k] at h; rcases h with h | h <;> cases h

/-- Option A: approve all six as proposed (text alternatives for rows 2 and 4). -/
def optionA : Prop := new1 ∧ new2 ∧ new3 ∧ new4 ∧ new5 ∧ new6

/-- Today's code satisfies option A, and no row's old sentence. -/
theorem current_code_satisfies_A : optionA :=
  ⟨row1.2, row2.2, row3.2, row4.2, row5.2, row6.2⟩

/-- Each row's old and new wording conflict: they cannot both describe the same code. -/
theorem rows_conflict :
    (old1 → new1 → False) ∧ (old2 → new2 → False) ∧ (old3 → new3 → False) ∧
    (old4 → new4 → False) ∧ (old5 → new5 → False) ∧ (old6 → new6 → False) := by
  refine ⟨fun h n => row1.1 h, fun h n => row2.1 h, fun h n => row3.1 h, fun h n => row4.1 h,
    fun h n => row5.1 h, fun h n => row6.1 h⟩

end AutoSE.Decisions.D140
