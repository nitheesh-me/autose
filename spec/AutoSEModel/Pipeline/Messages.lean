/-
What a run that ended early tells the person: a stop's message (`_cancellation_message`), the
time budget's (`_out_of_time`), a stage stuck on one failure (`give_up_if_stuck` in
`_run_stage`), how to review or revert the files already changed (`WorkflowRequest.review_words`,
`TERMINAL_REVIEW_CHANGES`, `gui.bridge.dashboard_review_changes`), and the answer of a turn that
raised (`logic.session.failure_message`). DR-009, DR-030, DR-045 and the `failure_message`
docstring.

A message is a list of segments, each a fixed text or a value the claims are about (the stage,
the reason, the files changed, the review words). `render` joins them into the string the
Python builds, and the differential tests compare that string with the Python's, so a claim
about a segment is a claim about the text.
-/
import AutoSEModel.Trace
import AutoSEModel.Session.Journal
import AutoSEModel.Pipeline.Runner
import AutoSEModel.Session.Store

namespace AutoSE.Pipeline.Messages

open AutoSE.Session.Journal (FileChange TurnR neverRestorable turnToUndo)

inductive Seg where
  | lit (s : String)
  | stage (s : String)
  | reason (s : String)
  /-- `', '.join(sorted(memory.artifacts)) or 'nothing yet'`. -/
  | kept (names : List String)
  | count (n : Nat)
  | files (paths : List String)
  | review (s : String)
  deriving DecidableEq, Repr

def joinComma (xs : List String) : String := ", ".intercalate xs

/-- `sorted` on strings: by code point, as Lean's `<` on `String`. -/
def sortStrs (xs : List String) : List String := xs.mergeSort (fun a b => decide (a ≤ b))

def Seg.render : Seg → String
  | .lit s | .stage s | .reason s | .review s => s
  | .kept [] => "nothing yet"
  | .kept ns => joinComma (sortStrs ns)
  | .count n => toString n
  | .files ps => joinComma ps

def render (m : List Seg) : String := String.join (m.map Seg.render)

/-! ## What was kept -/

/-- `_what_was_kept(memory, review)`: the artifacts, then the files already changed with how to
review or revert them. -/
@[py_mirror "logic.workflows.staged._what_was_kept"]
def whatWasKept (artifacts files : List String) (review : String) : List Seg :=
  [.lit "Kept so far: ", .kept artifacts, .lit "."] ++
  (if files.isEmpty then [] else
    [.lit " ", .count files.length, .lit " file(s) were already changed: ", .files files, .lit "."]
    ++ (if review == "" then [] else [.lit " ", .review review]))

/-- `_cancellation_message(stage, memory, reason, review)`. -/
@[py_mirror "logic.workflows.staged._cancellation_message"]
def cancellationMessage (stage : String) (artifacts files : List String) (reason review : String) :
    List Seg :=
  [.lit "Stopped at your request during the ", .stage stage, .lit " stage"] ++
  (if reason == "" then [] else [.lit " (", .reason reason, .lit ")"]) ++
  [.lit ". The task is NOT complete. "] ++ whatWasKept artifacts files review

/-- `TIME_BUDGET_REASON`. -/
def timeBudgetReason : String := "the time budget ran out"

/-- `StagedWorkflow._out_of_time`: `limit` is `describe_limit(bounds.time_budget, 'seconds')`. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._out_of_time"]
def outOfTime (limit stage : String) (artifacts files : List String) (review : String) :
    List Seg :=
  [.lit "The time budget (", .lit limit, .lit ") ran out during the ", .stage stage,
   .lit " stage. The task is not complete. "] ++ whatWasKept artifacts files review

/-- `_bound_reason`: the stop reason a bound's exception is recorded with. -/
@[py_mirror "logic.workflows.staged._bound_reason"]
def boundReason (timeBudget : Bool) : String :=
  if timeBudget then "time_budget_exhausted" else "attempts_exhausted"

/-! ## A stage's stop: the person's or the budget's (`_StageStop`)

Whose stop it is, is `Staged.stageStop`. -/

/-- `_StageStop.reason` and `.cause`, given whose stop it is. -/
@[py_mirror "logic.workflows.staged._StageStop.reason"]
def stopReasonCause (f : Option Staged.StopCause) (personReason : String) : String × String :=
  match f with
  | none => ("", "")
  | some .person => (personReason, "")
  | some .budget => (timeBudgetReason, "time_budget")

/-- The `agent_cancelled` event `BaseAgent._cancelled` emits: its message, `reason` and `cause`,
read once from the stop. -/
@[py_mirror "logic.common.agent.BaseAgent._cancelled"]
def agentCancelled (agentName : String) (rc : String × String) : String × String × String :=
  (if rc.1 == "" then agentName ++ " stopped at your request" else rc.1, rc.1, rc.2)

/-- `_run_stage` on an attempt its stop cut short (`stop_reason == "cancelled"`): the budget's
stop raises `_out_of_time`, recorded as `_bound_reason`'s `time_budget_exhausted`; anyone
else's raises `RunCancelled` with the stop's message, recorded as `cancelled`. The run's stop
reason and its answer. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._run_stage"]
def stoppedStage (cause : Option Staged.StopCause) (limit stage personReason review : String)
    (arts files : List String) : String × List Seg :=
  match cause with
  | some .budget => (boundReason true, outOfTime limit stage arts files review)
  | _ => ("cancelled", cancellationMessage stage arts files personReason review)

/-! ## A stage stuck on one failure -/

/-- `give_up_if_stuck`'s message: `said` is the reason as the person reads it (the parser's
complaint, or "each stopped before finishing (<stop reason>)."), with a full stop added. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._run_stage"]
def stuckMessage (n : Nat) (said tier : String) : List Seg :=
  let ends := said.endsWith "." || said.endsWith "!" || said.endsWith "?"
  [.lit "stopped after ", .count n, .lit " attempts in a row failed for the same reason: ",
   .reason said] ++ (if ends then [] else [.lit "."]) ++
  [.lit " Another attempt is unlikely to go differently with this model. To keep retrying, set tuning.",
   .lit tier, .lit ".max_format_retries to the number of retries to allow."]

/-! ## How to review or revert -/

/-- `TERMINAL_REVIEW_CHANGES`, which the terminal and the JSON adapter keep. -/
def terminalReview : String := "Review them with /diff; /undo puts back what it can."

def seeDiffAndUndo : String :=
  "Review them with \"See the diff\" below; \"Undo these changes\" there puts back what it can."
def seeDiff : String := "Review them with \"See the diff\" below."
def noCopyHead : String :=
  "AutoSE kept no copy of their contents, so they cannot be reviewed or undone here ("

/-- What `dashboard_review_changes` says, before it is rendered. -/
inductive DashReview where
  | diffAndUndo
  | diffOnly
  /-- Each change's path and why undo can never put it back. -/
  | noCopy (whys : List (String × String))
  | nothing
  deriving DecidableEq, Repr

/-- `gui.bridge.dashboard_review_changes`. -/
@[py_mirror "gui.bridge.dashboard_review_changes"]
def dashboardReview (cs : List FileChange) : DashReview :=
  if cs.any (fun c => (neverRestorable c).isNone) then .diffAndUndo
  else if cs.any (·.restorable) then .diffOnly
  else if cs.isEmpty then .nothing
  else .noCopy (cs.map fun c => (c.path, (neverRestorable c).getD ""))

def DashReview.render : DashReview → String
  | .diffAndUndo => seeDiffAndUndo
  | .diffOnly => seeDiff
  | .nothing => ""
  | .noCopy whys => noCopyHead ++ "; ".intercalate (whys.map fun (p, w) => p ++ ": " ++ w) ++ ")."

/-- The page's controls a review text names. -/
inductive Control where
  | seeTheDiff | undoTheseChanges
  deriving DecidableEq, Repr

def DashReview.controls : DashReview → List Control
  | .diffAndUndo => [.seeTheDiff, .undoTheseChanges]
  | .diffOnly => [.seeTheDiff]
  | .noCopy _ | .nothing => []

/-- `WorkflowRequest.review_changes`: fixed words, or the dashboard's function of the run's
recorded changes. -/
inductive Review where
  | fixed (s : String)
  | dashboard
  deriving DecidableEq, Repr

/-- `WorkflowRequest.review_words()`; `changes` is the journal's (empty with no journal). -/
@[py_mirror "logic.workflows.base.WorkflowRequest.review_words"]
def reviewWords (r : Review) (changes : List FileChange) : String :=
  match r with
  | .fixed s => s
  | .dashboard => (dashboardReview changes).render

/-- The words a session's runs get (`Session._review_changes`): the terminal's until an Adapter
calls `review_changes_with`, as the dashboard's bridge does when it opens a session. -/
@[py_mirror "logic.session.Session.review_changes_with" "gui.bridge.SessionBridge._open_session"]
def sessionReview (dashboard : Bool) : Review :=
  if dashboard then .dashboard else .fixed terminalReview

/-! ## The answer of a turn that raised -/

/-- What raised, as `failure_message` tells exceptions apart. -/
inductive Exc where
  /-- `MalformedToolCallError(message, reason=reason)`, an `AutoSEError`. -/
  | malformed (message reason : String)
  /-- Any other `AutoSEError`: `str(exc)` is its message. -/
  | autose (message : String)
  /-- Anything else: a bug; `type(exc).__name__` and `str(exc)`. -/
  | foreign (typeName message : String)
  deriving DecidableEq, Repr

/-- `str.strip()`, on the ASCII whitespace the differential tests draw from. -/
def strip (r : String) : String := r.trimAscii.toString

/-- `logic.session.failure_message`. `str.strip()` is `String.trim` on the ASCII whitespace the
differential tests draw from. -/
@[py_mirror "logic.session.failure_message"]
def failureMessage : Exc → String
  | .malformed m r =>
    if (strip r).isEmpty then m else "The model's reply was stopped: " ++ strip r ++ "."
  | .autose m => m
  | .foreign t m => t ++ ": " ++ m

/-! ## Claims -/

theorem mem_whatWasKept_files {arts files : List String} {review : String}
    (h : files ≠ []) : Seg.files files ∈ whatWasKept arts files review := by
  have : files.isEmpty = false := by cases files <;> simp_all
  simp [whatWasKept, this]

theorem mem_whatWasKept_review {arts files : List String} {review : String}
    (h : files ≠ []) (hr : review ≠ "") : Seg.review review ∈ whatWasKept arts files review := by
  have : files.isEmpty = false := by cases files <;> simp_all
  simp [whatWasKept, this, hr]

/-- A stop's message names the files it is given and the review words it is given. -/
theorem stop_names_files_and_review (stage reason review : String) (arts files : List String)
    (h : files ≠ []) (hr : review ≠ "") :
    Seg.files files ∈ cancellationMessage stage arts files reason review ∧
    Seg.review review ∈ cancellationMessage stage arts files reason review := by
  constructor <;> simp only [cancellationMessage, List.mem_append]
  · exact Or.inr (mem_whatWasKept_files h)
  · exact Or.inr (mem_whatWasKept_review h hr)

/-- A file written and then written back to what it held, in one run: the journal records the
first write and drops the change at the second (#50), while `RequestMemory.note_file_changed`,
which `track_changes` calls for every accepted write that changed the file, keeps the path. -/
def editedBack : Session.Journal.Journal :=
  Session.Journal.recordP
    (Session.Journal.recordP {} "a.py" (some [1]) (some [2]) true none none)
    "a.py" (some [2]) (some [1]) true none none

/-- The files the run's memory lists after `editedBack`'s two writes. -/
def editedBackFiles : List String := ["a.py"]

/-- `ChangeJournal.holds(path)` (#207): the journal still holds a change to the path (paths as the
journal displays them). A file written back to what it held holds none (#50). -/
@[py_mirror "logic.common.changes.ChangeJournal.holds"]
def holds (j : Session.Journal.Journal) (p : String) : Bool := j.changes.any (·.path == p)

/-- The files `_what_was_kept` names since #207: those the run's memory lists that the journal
still holds a change to. -/
@[py_mirror "logic.workflows.staged._what_was_kept" "logic.workflows.staged._cancellation_message"]
def keptFiles (files : List String) (j : Session.Journal.Journal) : List String :=
  files.filter (holds j)

/-- Before #207: stopped on the dashboard after a file was written and written back, the message
said `a.py` was already changed, but the dashboard's review words for a run whose journal holds no
change are empty, so it said nothing of how to review or revert it. Untagged: the record of the
finding (DR-045.c15, nitheesh-me/autose#207). -/
theorem edited_back_file_named_without_review :
    let msg := cancellationMessage "execute" ["plan"] editedBackFiles ""
      (reviewWords (sessionReview true) editedBack.changes)
    editedBack.changes = [] ∧ Seg.files ["a.py"] ∈ msg ∧
      msg.all (fun s => match s with | .review _ => false | _ => true) = true := by
  decide +kernel

/-- Since #207 the written-back file is not named: the journal holds no change to it. -/
example : keptFiles editedBackFiles editedBack = [] ∧
    (cancellationMessage "execute" ["plan"] (keptFiles editedBackFiles editedBack) ""
      (reviewWords (sessionReview true) editedBack.changes)).all
      (fun s => match s with | .files _ => false | _ => true) = true := by
  decide +kernel

/-- Review words for a journal holding a change are never empty, on either Adapter. -/
theorem review_words_nonempty (dashboard : Bool) (cs : List FileChange) (h : cs ≠ []) :
    reviewWords (sessionReview dashboard) cs ≠ "" := by
  cases dashboard
  · simp [sessionReview, reviewWords, terminalReview]
  · simp only [sessionReview, reviewWords, ↓reduceIte, dashboardReview]
    split
    · simp [DashReview.render, seeDiffAndUndo]
    · split
      · simp [DashReview.render, seeDiff]
      · have : cs.isEmpty = false := by simpa using h
        simp only [this, Bool.false_eq_true, ↓reduceIte, DashReview.render]
        intro e
        have := congrArg String.length e
        simp [noCopyHead] at this

/-- **DR-045.c15** (fixed by #207): "That message names the files already changed and how to review
or revert them." The files a stop's message names are those the journal still holds a change to,
and when it names any, it also says how to review or revert them, in either Adapter's words. -/
@[dr_claim "DR-045.c15"]
theorem stop_names_held_files_and_review (dashboard : Bool) (stage reason : String)
    (arts files : List String) (j : Session.Journal.Journal) :
    (∀ p ∈ keptFiles files j, holds j p = true) ∧
    (keptFiles files j ≠ [] →
      Seg.files (keptFiles files j) ∈ cancellationMessage stage arts (keptFiles files j) reason
        (reviewWords (sessionReview dashboard) j.changes) ∧
      ∃ w, w ≠ "" ∧ Seg.review w ∈ cancellationMessage stage arts (keptFiles files j) reason
        (reviewWords (sessionReview dashboard) j.changes)) := by
  refine ⟨fun p hp => (List.mem_filter.mp hp).2, fun hk => ?_⟩
  have hc : j.changes ≠ [] := by
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hk
    have := (List.mem_filter.mp hp).2
    simp only [holds, List.any_eq_true] at this
    obtain ⟨c, hc, _⟩ := this
    exact List.ne_nil_of_mem hc
  have hr := review_words_nonempty dashboard _ hc
  have := stop_names_files_and_review stage reason _ arts _ hk hr
  exact ⟨this.1, _, hr, this.2⟩

/-- DR-045: how to review or revert is said in the Adapter's words: the message carries exactly
`review_words()` of the request, which is the session's words, terminal or dashboard. -/
@[dr_claim "DR-045.c16"]
theorem review_in_adapter_words (dashboard : Bool) (changes : List FileChange) (stage reason : String)
    (arts files : List String) (h : files ≠ [])
    (hr : reviewWords (sessionReview dashboard) changes ≠ "") :
    Seg.review (reviewWords (sessionReview dashboard) changes) ∈
      cancellationMessage stage arts files reason (reviewWords (sessionReview dashboard) changes) ∧
    reviewWords (sessionReview dashboard) changes =
      (if dashboard then (dashboardReview changes).render else terminalReview) := by
  refine ⟨(stop_names_files_and_review _ _ _ _ _ h hr).2, ?_⟩
  cases dashboard <;> rfl

/-- `"/diff"` occurs in a string. -/
def hasInfix (needle hay : List Char) : Bool :=
  match hay with
  | [] => needle.isEmpty
  | c :: cs => needle.isPrefixOf (c :: cs) || hasInfix needle cs

/-- DR-045: the terminal names `/diff` and `/undo`. -/
@[dr_claim "DR-045.c17"]
theorem terminal_names_diff_and_undo (changes : List FileChange) :
    reviewWords (sessionReview false) changes = terminalReview ∧
    hasInfix "/diff".toList terminalReview.toList = true ∧
    hasInfix "/undo".toList terminalReview.toList = true := by
  refine ⟨rfl, ?_, ?_⟩ <;> decide +kernel

/-- **DR-045.c20.** A stop's message keeps the words of the Adapter it ran under. A stop's
message is the turn's answer, made with `review_words()` of the session it ran in (the
dashboard's words when the bridge opened the session, the terminal's otherwise:
`sessionReview`): a stop by the person (`cancellationMessage`) or by the time budget
(`outOfTime`). Stored and opened again, by the same Adapter or another, any answer is the same
text, so the review words in it are still the ones it was made with. The JSON adapter
(`tui.headless`) never calls `review_changes_with` (only the bridge does, checked against the
source by `test_sessions_start_with_the_terminal_words_and_the_dashboard_sets_its_own`), so its
runs keep the terminal's words. -/
@[dr_claim "DR-045.c20"]
theorem stop_keeps_its_adapter_words (dashboard : Bool) (changes : List FileChange)
    (stage reason limit : String) (arts files : List String) (h : files ≠ [])
    (hr : reviewWords (sessionReview dashboard) changes ≠ "") :
    let words := reviewWords (sessionReview dashboard) changes
    (∀ msg : List Seg, Session.Store.reopenedAnswer (render msg) = render msg) ∧
    Seg.review words ∈ cancellationMessage stage arts files reason words ∧
    Seg.review words ∈ outOfTime limit stage arts files words ∧
    reviewWords (sessionReview false) changes = terminalReview := by
  refine ⟨fun _ => rfl, (stop_names_files_and_review _ _ _ _ _ h hr).2, ?_, rfl⟩
  simp only [outOfTime, List.mem_append]
  exact Or.inr (mem_whatWasKept_review h hr)

/-- DR-045: the dashboard's words never name the session bar's Changes button: no text AutoSE
itself writes into `dashboard_review_changes`'s message holds "Changes" — its fixed wording, and
the reasons `never_restorable` gives (`CHANGED_DURING_RUN`, the default too-large reason, the
journal's too-large reason and its past-the-cap reason for the shipped 500-file cap). Only a
file's own path could. -/
@[dr_claim "DR-045.c19"]
theorem dashboard_never_names_changes_button :
    [seeDiffAndUndo, seeDiff, noCopyHead, ": ", "; ", ").",
     Session.Journal.changedDuringRun, Session.Journal.defaultTooLarge,
     Session.Journal.tooLargeReason, Session.Journal.pastCapReason 500].all
      (fun s => !hasInfix "Changes".toList s.toList) = true := by
  decide +kernel

theorem undo_mem_controls (d : DashReview) :
    Control.undoTheseChanges ∈ d.controls ↔ d = .diffAndUndo := by
  cases d <;> simp [DashReview.controls]

theorem dash_eq_diffAndUndo (cs : List FileChange) :
    dashboardReview cs = .diffAndUndo ↔ cs.any (fun c => (neverRestorable c).isNone) = true := by
  unfold dashboardReview
  by_cases h1 : cs.any (fun c => (neverRestorable c).isNone) = true
  · simp [h1]
  · simp only [h1]
    by_cases h2 : cs.any (·.restorable) = true
    · simp [h2]
    · by_cases h3 : cs.isEmpty = true <;> simp [h2, h3]

theorem scanDown_top {α : Type} (f : Nat → Option α) (k : Nat) (a : α) (h : f k = some a) :
    Session.Journal.scanDown f 0 (k + 1) = some a := by
  simp [Session.Journal.scanDown, h]

/-- DR-045: "Undo these changes" is named exactly when undo could put back one of the stopped
run's changes, and then the stopped run, the newest, is the one `_turn_to_undo` picks, which is
the run the button reverts. -/
@[dr_claim "DR-045.c21"]
theorem undo_named_only_when_restorable (cs : List FileChange) (earlier : List TurnR) :
    (Control.undoTheseChanges ∈ (dashboardReview cs).controls ↔
      ∃ c ∈ cs, neverRestorable c = none) ∧
    ((∃ c ∈ cs, neverRestorable c = none) →
      turnToUndo (earlier ++ [{ changes := cs }]) = some earlier.length) := by
  constructor
  · rw [undo_mem_controls, dash_eq_diffAndUndo]
    simp [List.any_eq_true, Option.isNone_iff_eq_none]
  · rintro ⟨c, hc, hn⟩
    unfold turnToUndo
    have hlen : (earlier ++ [({ changes := cs } : TurnR)]).length = earlier.length + 1 := by simp
    rw [hlen]
    have hb : Session.Journal.blocker (earlier ++ [{ changes := cs }]) earlier.length c.path = none := by
      unfold Session.Journal.blocker
      rw [hlen]
      simp only [Session.Journal.scanDown]
      simp
      intro h; exact absurd h (by omega)
    have hcan : Session.Journal.canUndo (earlier ++ [{ changes := cs }]) earlier.length c = true := by
      simp [Session.Journal.canUndo, hn, hb]
    have hget : (earlier ++ [({ changes := cs } : TurnR)]).getD earlier.length {} = { changes := cs } := by
      simp
    rw [scanDown_top _ earlier.length earlier.length (by
      simp only [hget]
      have : cs.any (Session.Journal.canUndo (earlier ++ [{ changes := cs }]) earlier.length) = true :=
        List.any_eq_true.mpr ⟨c, hc, hcan⟩
      simp [this])]

/-- DR-045: when AutoSE kept no copy of any of the run's changes, the message names no control
and gives each file's reason it cannot be reviewed or undone. -/
@[dr_claim "DR-045.c22"]
theorem no_copy_names_no_control (cs : List FileChange) (hne : cs ≠ [])
    (h : ∀ c ∈ cs, c.restorable = false) :
    dashboardReview cs = .noCopy (cs.map fun c => (c.path, (neverRestorable c).getD "")) ∧
    (dashboardReview cs).controls = [] ∧
    ∀ c ∈ cs, ∃ w, neverRestorable c = some w := by
  have hn : ∀ c ∈ cs, neverRestorable c = some (if c.reason == "" then
      Session.Journal.defaultTooLarge else c.reason) := by
    intro c hc; simp [neverRestorable, h c hc]
  have h1 : cs.any (fun c => (neverRestorable c).isNone) = false := by
    simp only [List.any_eq_false]; intro c hc; simp [hn c hc]
  have h2 : cs.any (·.restorable) = false := by
    simp only [List.any_eq_false]; intro c hc; simp [h c hc]
  have h3 : cs.isEmpty = false := by cases cs <;> simp_all
  refine ⟨?_, ?_, fun c hc => ⟨_, hn c hc⟩⟩
  · simp [dashboardReview, h1, h2, h3]
  · simp [dashboardReview, h1, h2, h3, DashReview.controls]

/-- DR-009: a stage stopped by the budget (the person had not asked) reports `agent_cancelled`
with the reason "the time budget ran out"; the runner keeps nothing of the stopped stage (a
cancelled attempt is `.cancelled`, which holds no memory) and ends the run
`time_budget_exhausted`, not `cancelled`, with the out-of-time message, which names what was
kept and the files already changed. -/
@[dr_claim "DR-009.c8"]
theorem time_budget_stop (agentName personReason limit stage review : String)
    (arts files : List String) (cap : Option Nat) (rescope : Bool) (m : Runner.Mem)
    (last : Option Runner.Reason) (run n : Nat) (rest : List Runner.AttemptObs)
    (hcap : Runner.exceeded cap n = false) (hf : files ≠ []) :
    let cause := Staged.stageStop false true
    (agentCancelled agentName (stopReasonCause cause personReason)).2.1 = timeBudgetReason ∧
    (agentCancelled agentName (stopReasonCause cause personReason)).2.2 = "time_budget" ∧
    Runner.runStageFrom cap rescope m last run n (⟨false, .cancelled⟩ :: rest) = .cancelled ∧
    stoppedStage cause limit stage personReason review arts files =
      ("time_budget_exhausted", outOfTime limit stage arts files review) ∧
    Seg.kept arts ∈ outOfTime limit stage arts files review ∧
    Seg.files files ∈ outOfTime limit stage arts files review := by
  refine ⟨rfl, rfl, ?_, rfl, ?_, ?_⟩
  · simp [Runner.runStageFrom, hcap]
  · simp [outOfTime, whatWasKept]
  · simp only [outOfTime, List.mem_append]; exact Or.inr (mem_whatWasKept_files hf)

/-- DR-030 (#130): the stage that failed the same way five times says why: its message carries
the reason as the person reads it. -/
@[dr_claim "DR-030.c26"]
theorem stuck_names_reason (n : Nat) (said tier : String) :
    Seg.reason said ∈ stuckMessage n said tier := by
  simp [stuckMessage]

/-- `failure_message`'s docstring: AutoSE's own errors are written for the user, so the answer
is the error's own words with no type name; a reply the runtime could not use shows its words
for the person when it has them; anything else is a bug, shown with its type name. -/
@[dr_claim "CODE.failure-message-for-user"]
theorem own_errors_for_user (m r t : String) :
    failureMessage (.autose m) = m ∧
    ((strip r).isEmpty = false →
      failureMessage (.malformed m r) = "The model's reply was stopped: " ++ strip r ++ ".") ∧
    ((strip r).isEmpty = true → failureMessage (.malformed m r) = m) ∧
    failureMessage (.foreign t m) = t ++ ": " ++ m := by
  refine ⟨rfl, fun h => ?_, fun h => ?_, rfl⟩ <;> simp [failureMessage, h]

end AutoSE.Pipeline.Messages
