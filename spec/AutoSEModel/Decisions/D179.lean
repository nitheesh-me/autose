/-
Decision #179 (https://github.com/nitheesh-me/autose/discussions/179, #4 part 2): how should a
configured time budget stop a stage in the middle?

The runner model (`AutoSE.Staged.run`) gives each stage one duration, so it cannot say anything
inside a stage. This file uses a small explicit abstraction of one stage instead:

* a stage is a list of steps, each a model request (streamed or not) or a command, with how long
  it takes; a budget is how many seconds the stage has left when it starts;
* a *stopper* gives the time at which the stage ends, given the budget and the steps;
* a *reporter* gives the events the agent emits when the budget stops a stage in the middle;
* a *keeper* says what of the stopped stage survives: the files it wrote, and its text.

Today's code (after #177) never stops a stage in the middle: the stage runs to its end and the
run then ends `time_budget_exhausted` (`AutoSE.Staged.overrun_stopped_late`). So today's stopper
runs every step, the reporter emits nothing, and the keeper keeps the files and drops the text.

None of these theorems is tagged; they record the decision, not a claim.
-/

namespace AutoSE.Decisions.D179

/-! ## Question 1: where is a stage stopped? -/

inductive Kind where
  | request (streamed : Bool)
  | command
  deriving DecidableEq, Repr

structure Step where
  kind : Kind
  dur : Nat
  deriving DecidableEq, Repr

/-- When the stage ends, given the seconds it had and its steps. -/
abbrev Stopper := Nat → List Step → Nat

/-- Today: the stage runs every step; the budget is looked at only after it (#177). -/
def today : Stopper := fun _ steps => (steps.map (·.dur)).sum

/-- A stopper that looks at the clock before each step and stops there once the budget is
spent; `cut k` says whether a step of kind `k` already running is cut off at the budget. -/
def stopper (cut : Kind → Bool) : Stopper := fun budget steps =>
  let rec go : Nat → List Step → Nat
    | t, [] => t
    | t, s :: rest =>
      if t ≥ budget then t
      else if cut s.kind && t + s.dur > budget then budget
      else go (t + s.dur) rest
  go 0 steps

/-- Option A: between rounds and tool calls only. -/
def betweenSteps : Stopper := stopper fun _ => false
/-- Option B: as a person's stop is: a streaming reply is abandoned too. -/
def asAStop : Stopper := stopper fun | .request true => true | _ => false
/-- Option C: a running command is stopped too. -/
def alsoCommands : Stopper := stopper fun | .request false => false | _ => true

/-- Three 2 s rounds against a 3 s budget. -/
def rounds : List Step := [⟨.request false, 2⟩, ⟨.request false, 2⟩, ⟨.request false, 2⟩]
/-- One reply that streams for 10 s. -/
def longStream : List Step := [⟨.request true, 10⟩]
/-- One command that runs for 10 s. -/
def longCommand : List Step := [⟨.command, 10⟩]

/-- The stage stops at the first step boundary past the budget. -/
def stopsBetweenSteps (S : Stopper) : Prop := S 3 rounds = 4
/-- A reply still streaming at the budget is cut off there. -/
def cutsStreams (S : Stopper) : Prop := S 3 longStream = 3
/-- A command still running at the budget is cut off there. -/
def cutsCommands (S : Stopper) : Prop := S 3 longCommand = 3

def option1A (S : Stopper) : Prop := stopsBetweenSteps S ∧ ¬ cutsStreams S ∧ ¬ cutsCommands S
def option1B (S : Stopper) : Prop := stopsBetweenSteps S ∧ cutsStreams S ∧ ¬ cutsCommands S
def option1C (S : Stopper) : Prop := stopsBetweenSteps S ∧ cutsStreams S ∧ cutsCommands S

/-- Today's code meets none of them: it runs all three rounds (6 s against 3 s). -/
theorem today_meets_no_option1 :
    today 3 rounds = 6 ∧ ¬ option1A today ∧ ¬ option1B today ∧ ¬ option1C today := by
  unfold option1A option1B option1C stopsBetweenSteps cutsStreams cutsCommands today rounds
    longStream longCommand
  decide

theorem betweenSteps_is_1A : option1A betweenSteps := by
  unfold option1A stopsBetweenSteps cutsStreams cutsCommands betweenSteps stopper rounds
    longStream longCommand
  decide

theorem asAStop_is_1B : option1B asAStop := by
  unfold option1B stopsBetweenSteps cutsStreams cutsCommands asAStop stopper rounds
    longStream longCommand
  decide

theorem alsoCommands_is_1C : option1C alsoCommands := by
  unfold option1C stopsBetweenSteps cutsStreams cutsCommands alsoCommands stopper rounds
    longStream longCommand
  decide

/-- The three options exclude one another. -/
theorem option1_conflicts (S : Stopper) :
    (option1A S → ¬ option1B S) ∧ (option1A S → ¬ option1C S) ∧ (option1B S → ¬ option1C S) :=
  ⟨fun a b => a.2.1 b.2.1, fun a c => a.2.1 c.2.1, fun b c => b.2.2 c.2.2⟩

/-- DR-030 keeps the command timeout as the one bound on a running command: nothing watching
the stop cuts a command short. Option C conflicts with that. -/
def commandsBoundOnlyByTimeout (S : Stopper) : Prop := ¬ cutsCommands S

theorem option1C_conflicts_DR030 (S : Stopper) : option1C S → ¬ commandsBoundOnlyByTimeout S :=
  fun c h => h c.2.2

/-! ## Question 2: how is a stop in the middle of a stage reported? -/

/-- What the agent emits. `cancelled atYourRequest`: `agent_cancelled`, worded "stopped at your
request" when `atYourRequest`, else from its reason. `outOfTime`: a new event. -/
inductive Ev where
  | cancelled (atYourRequest : Bool)
  | outOfTime
  deriving DecidableEq, Repr

inductive Cause where
  | person
  | budget
  deriving DecidableEq, Repr

/-- The events the agent emits when a stage is stopped in the middle, by cause. -/
abbrev Reporter := Cause → List Ev

/-- The stop machinery as it is, reused for the budget with no change: `agent_cancelled` with no
reason, which the agent words "stopped at your request". -/
def reuseAsIs : Reporter := fun _ => [.cancelled true]

/-- Today: only a person's stop stops a stage in the middle; the budget emits nothing. -/
def todayR : Reporter := fun | .person => [.cancelled true] | .budget => []

/-- A budget stop never says it was the person's. -/
def honest (R : Reporter) : Prop := .cancelled true ∉ R .budget

def option2A (R : Reporter) : Prop := R .budget = [.cancelled false]
def option2B (R : Reporter) : Prop := R .budget = [.outOfTime]
def option2C (R : Reporter) : Prop := R .budget = []

/-- Every option is honest; reusing the stop with no reason is not. -/
theorem options2_honest (R : Reporter) :
    (option2A R → honest R) ∧ (option2B R → honest R) ∧ (option2C R → honest R) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    simp only [option2A, option2B, option2C] at h <;> simp [honest, h]

theorem reuse_as_is_not_honest : ¬ honest reuseAsIs := by simp [honest, reuseAsIs]

/-- Today's code meets C, trivially: the budget never stops a stage in the middle. -/
theorem today_meets_2C : option2C todayR ∧ honest todayR := by
  simp [option2C, honest, todayR]

theorem option2_conflicts (R : Reporter) :
    (option2A R → ¬ option2B R) ∧ (option2A R → ¬ option2C R) ∧ (option2B R → ¬ option2C R) := by
  unfold option2A option2B option2C
  refine ⟨fun a b => ?_, fun a c => ?_, fun b c => ?_⟩
  · rw [a] at b; simp at b
  · rw [a] at c; simp at c
  · rw [b] at c; simp at c

/-! ## Question 3: what happens to the stopped stage's partial work?

Decided 3B, "as a person's stop", with the coordinator's reading (#187): an out-of-time stop
behaves like a person's stop in every way but the reason it gives. A person's stop keeps the last
finished reply of a `spark` call, but nothing of a stopped *stage* (`StageAgent.
keeps_a_stopped_reply = False`, #150, #175): the run keeps the finished stages' artifacts and the
files. So in a staged run, which is where a time budget applies, 3B keeps no text of the stopped
stage (`option3B_in_a_stage`). -/

/-- What survives a stop: the files the stage wrote, and the text it shows. `none`: no text;
`some true`: the last finished reply; `some false`: a reply cut off mid-stream. -/
structure Kept where
  files : Bool
  text : Option Bool
  deriving DecidableEq, Repr

/-- What survives, given whether the call is a stage of a staged run, and whether it had a
finished reply when it was stopped. -/
abbrev Keeper := Bool → Bool → Kept

/-- Today, the boundary check: files kept (DR-024), no text. -/
def todayK : Keeper := fun _ _ => ⟨true, none⟩

/-- A person's stop (DR-030, #150): files kept; the last finished reply of a `spark` call, if
any, and nothing of a stopped stage (`keeps_a_stopped_reply`). -/
def asAStopK : Keeper := fun staged finished =>
  ⟨true, if !staged && finished then some true else none⟩

/-- DR-024: what a run wrote is kept, and `/undo` reverts it. -/
def keepsFiles (K : Keeper) : Prop := ∀ st f, (K st f).files = true

/-- Never shows a reply cut off mid-stream as the answer (#150). -/
def noCutText (K : Keeper) : Prop := ∀ st f, (K st f).text ≠ some false

/-- Option A: drop the partial text everywhere. -/
def option3A (K : Keeper) : Prop := keepsFiles K ∧ ∀ st f, (K st f).text = none
/-- Option B, as decided: as a person's stop: nothing of a stopped stage, the last finished
reply of a `spark` call. -/
def option3B (K : Keeper) : Prop :=
  keepsFiles K ∧ noCutText K ∧ (∀ f, (K true f).text = none) ∧
    (K false true).text = some true ∧ (K false false).text = none

theorem today_meets_3A : option3A todayK := by simp [option3A, keepsFiles, todayK]

theorem asAStop_meets_3B : option3B asAStopK := by
  refine ⟨fun _ _ => rfl, fun st f => ?_, fun f => rfl, rfl, rfl⟩
  cases st <;> cases f <;> simp [asAStopK]

/-- In a staged run, where the time budget applies, B keeps no text of the stopped stage: the
same as A there. -/
theorem option3B_in_a_stage (K : Keeper) (h : option3B K) (f : Bool) : (K true f).text = none :=
  h.2.2.1 f

/-- A and B differ only on a `spark` call with a finished reply, which no time budget stops. -/
theorem option3_conflicts (K : Keeper) : option3A K → ¬ option3B K :=
  fun a b => by have := b.2.2.2.1; rw [a.2 false true] at this; simp at this

end AutoSE.Decisions.D179
