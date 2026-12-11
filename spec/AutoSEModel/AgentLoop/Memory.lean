/-
DR-004's execution-memory scopes (`src/logic/common/memory.py`) and what crosses between them:

* `SessionMemory.record` / `_absorb`, with the summariser as an oracle (its text, or `none` when it
  raised);
* `RequestMemory.put` and the retry digest (`record_attempt`);
* what a turn promotes into session memory (`Session._record`, `StagedWorkflow._final_answer`);
* how recorded command output is rendered into Validate's input (`commands_section`).

Text is `String`; Python's `strip()` is `trimList` over `Char.isWhitespace`.
-/
import AutoSEModel.Trace

namespace AutoSE.AgentLoop

def ws (c : Char) : Bool := c.isWhitespace

/-- `str.strip()`. -/
def trimList (cs : List Char) : List Char := ((cs.dropWhile ws).reverse.dropWhile ws).reverse

/-- `str.rstrip()`. -/
def rstripList (cs : List Char) : List Char := (cs.reverse.dropWhile ws).reverse

/-! ### `SessionMemory` -/

structure Session where
  exchanges : List (String × String) := []
  summary : String := ""
  dropped : Nat := 0
  failures : Nat := 0
  deriving Repr, DecidableEq

structure SessionCfg where
  /-- The verbatim bound; `none` is DR-030's "no limit" (a configured negative, since #55). -/
  maxVerbatim : Option Nat := some 4
  /-- The summary bound; `none` keeps the whole summary. -/
  maxSummary : Option Nat := some 2000
  /-- Whether a summariser is attached (`compress is not None`). -/
  compress : Bool := true

/-- `SessionMemory._absorb`. `out` is the summariser's text, `none` when it raised. The second
component is everything it logs or emits: nothing. -/
@[py_mirror "logic.common.memory.SessionMemory._absorb"]
def absorb (cfg : SessionCfg) (out : Option String) (s : Session) : Session × List String :=
  -- no summariser, or a summary capped at nothing (#55): drop without a compression call
  if !cfg.compress || cfg.maxSummary == some 0 then ({ s with dropped := s.dropped + 1 }, []) else
  match out with
  | none => ({ s with dropped := s.dropped + 1, failures := s.failures + 1 }, [])
  | some t =>
    let kept := match cfg.maxSummary with
      | none => trimList t.toList
      | some k => (trimList t.toList).take k
    ({ s with summary := String.ofList kept }, [])

def rebound (cfg : SessionCfg) : Nat → List (Option String) → Session → Session × List String
  | 0, _, s => (s, [])
  | n + 1, outs, s =>
    if (match cfg.maxVerbatim with | none => false | some k => decide (s.exchanges.length > k)) then
      match s.exchanges with
      | [] => (s, [])
      | _ :: es =>
        let a := absorb cfg outs.head?.join { s with exchanges := es }
        let b := rebound cfg n outs.tail a.1
        (b.1, a.2 ++ b.2)
    else (s, [])

/-- `SessionMemory.record`: append, then re-bound. -/
@[py_mirror "logic.common.memory.SessionMemory.record"]
def record (cfg : SessionCfg) (outs : List (Option String)) (prompt answer : String)
    (s : Session) : Session × List String :=
  rebound cfg (s.exchanges.length + 1) outs { s with exchanges := s.exchanges ++ [(prompt, answer)] }

/-- With no verbatim bound, re-bounding never drops or folds anything (`_over_verbatim()` is never
true). -/
theorem rebound_unbounded (cfg : SessionCfg) (h : cfg.maxVerbatim = none) (n : Nat)
    (outs : List (Option String)) (s : Session) : rebound cfg n outs s = (s, []) := by
  cases n <;> simp [rebound, h]

/-- With both bounds at zero, re-bounding (given enough fuel) folds away every exchange, calls no
summariser, and leaves the summary as it was (#55). -/
theorem rebound_zero (compress : Bool) (n : Nat) (outs : List (Option String)) (s : Session)
    (h : s.exchanges.length ≤ n) :
    let r := rebound { maxVerbatim := some 0, maxSummary := some 0, compress } n outs s
    r.1.exchanges = [] ∧ r.1.summary = s.summary ∧ r.2 = [] := by
  induction n generalizing outs s with
  | zero => simp_all [rebound]
  | succ n ih =>
    match hs : s.exchanges with
    | [] => simp [rebound, hs]
    | e :: es =>
      have hl : es.length ≤ n := by simp [hs] at h; omega
      have := ih outs.tail { s with exchanges := es, dropped := s.dropped + 1 } hl
      simp [rebound, hs, absorb]
      exact ⟨this.1, this.2.1, this.2.2⟩

def Session.size (s : Session) : Nat :=
  s.summary.length + (s.exchanges.map fun (p, a) => p.length + a.length).sum

/-- DR-004: "Every scope has a hard cap and fails explicitly on overflow rather than growing
unbounded." `SessionMemory` caps the number of verbatim exchanges and the summary, but not an
exchange: no bound holds on what one `record` stores, and none is reported (the same holds for
`AgentMemory.messages`, which grows by every round of an unlimited call). -/
@[dr_refutes "DR-004.c3" 26]
theorem session_memory_unbounded :
    ¬ ∃ B, ∀ answer : String, (record {} [] "p" answer {}).1.size ≤ B := by
  intro ⟨B, h⟩
  have := h (String.ofList (List.replicate (B + 1) 'x'))
  simp [record, rebound, Session.size] at this
  omega

/-- Fact table: code outside `memory.py` that reads `SessionMemory.dropped` or
`SessionMemory.compression_failures` (recomputed from `src/` by the differential tests). -/
def droppedReaders : List String := []

/-- DR-004: "if compression fails, the oldest raw exchange is dropped (logged, not silent)". It is
dropped, and two counters go up, but nothing is logged or emitted, and nothing in AutoSE reads
the counters: the loss is silent. -/
@[dr_refutes "DR-004.c4" 27]
theorem failed_compression_silent (cfg : SessionCfg) (s : Session) (hc : cfg.compress = true)
    (hz : cfg.maxSummary ≠ some 0) :
    absorb cfg none s = ({ s with dropped := s.dropped + 1, failures := s.failures + 1 }, []) ∧
    droppedReaders = [] := by
  simp [absorb, hc, hz, droppedReaders]

/-- `SessionMemory.record` when the first summariser call it makes is interrupted: the second
ctrl-c raises `KeyboardInterrupt`, a `BaseException`, inside the summary request.
`record` pops the oldest exchange before `_absorb` calls the summariser, and `_absorb` catches
only `Exception`, so the interrupt leaves `record` with the exchange already gone and neither
counter moved. The second component is whether the interrupt escaped (no summariser call is
made when none is attached or the summary is capped at nothing, so there is nothing to
interrupt). -/
@[py_mirror "logic.common.memory.SessionMemory.record"
  "logic.common.memory.SessionMemory._absorb"]
def recordInterrupted (cfg : SessionCfg) (prompt answer : String) (s : Session) :
    Session × Bool :=
  let s1 := { s with exchanges := s.exchanges ++ [(prompt, answer)] }
  let over := match cfg.maxVerbatim with
    | none => false
    | some k => decide (s1.exchanges.length > k)
  if !over then (s1, false) else
  if !cfg.compress || cfg.maxSummary == some 0 then ((record cfg [] prompt answer s).1, false) else
  match s1.exchanges with
  | [] => (s1, false)
  | _ :: es => ({ s1 with exchanges := es }, true)

/-- DR-004: "if compression fails, the oldest raw exchange is dropped (logged, not silent)".
A summary request ended by ctrl-c is a compression that failed, but the oldest exchange is
dropped with nothing logged or emitted and neither `dropped` nor `compression_failures` moved:
the loss leaves no trace at all (#27 is the `Exception` path, where at least the counters
move). -/
@[dr_refutes "DR-004.c4" 129]
theorem interrupted_compression_uncounted :
    let r := recordInterrupted { maxVerbatim := some 1 } "second" "2" { exchanges := [("first", "1")] }
    r.2 = true ∧ r.1.exchanges = [("second", "2")] ∧ r.1.summary = "" ∧
      r.1.dropped = 0 ∧ r.1.failures = 0 := by
  decide +kernel

/-! ### What a turn promotes -/

/-- A finished turn, with the intermediate state it carries. -/
structure Turn where
  prompt : String
  answer : String
  succeeded : Bool
  artifacts : List (String × String) := []
  transcript : List String := []
  deriving Repr

/-- `Session._record`, the memory part: only a succeeded turn's `(prompt, answer)`. -/
@[py_mirror "logic.session.Session._record"]
def promote (cfg : SessionCfg) (outs : List (Option String)) (t : Turn) (s : Session) :
    Session × List String :=
  if t.succeeded then record cfg outs t.prompt t.answer s else (s, [])

/-- DR-004: `RequestMemory` → `SessionMemory` distills to the final `(prompt, answer)` pair: two
turns that agree on those are promoted identically, whatever artifacts or tool transcript each
held. -/
@[dr_claim "DR-004.c10"]
theorem promotes_final_pair_only (cfg : SessionCfg) (outs : List (Option String))
    (t u : Turn) (s : Session)
    (hp : t.prompt = u.prompt) (ha : t.answer = u.answer) (hs : t.succeeded = u.succeeded) :
    promote cfg outs t s = promote cfg outs u s := by
  simp [promote, hp, ha, hs]

/-- `StagedWorkflow._final_answer`: the execution summary (or the plan), then the ledger summary. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._final_answer"]
def finalAnswer (artifacts : List (String × String)) (ledger : Option String) : String :=
  let first := (artifacts.lookup "execution_summary").getD ""
  let first := if first = "" then (artifacts.lookup "plan").getD "" else first
  let parts := ([first] ++ ledger.toList).filter (· ≠ "")
  String.ofList (trimList (String.intercalate "\n\n" parts).toList)

/-- DR-004: `SessionMemory` "Never sees raw tool-call transcripts or full per-stage artifacts."
A completed `craft` turn's answer is the Execute stage's artifact, whole, and it is what session
memory keeps. -/
@[dr_refutes "DR-004.c1" 25]
theorem session_keeps_stage_artifact :
    let art := "EXEC ARTIFACT FULL TEXT"
    let t : Turn := ⟨"q", finalAnswer [("execution_summary", art)] none, true,
      [("execution_summary", art)], []⟩
    (promote {} [] t {}).1.exchanges = [("q", art)] := by
  decide +kernel

/-! ### `RequestMemory` -/

/-- `RequestMemory.put`: `none` is `ArtifactTooLargeError`. -/
@[py_mirror "logic.common.memory.RequestMemory.put"]
def put (max : Nat) (arts : List (String × String)) (name content : String) :
    Option (List (String × String)) :=
  if content.length > max then none
  else some ((arts.filter (fun p => p.1 != name)) ++ [(name, content)])

theorem lookup_filter_ne (l : List (String × String)) (n : String) :
    (l.filter (fun p => p.1 != n)).lookup n = none := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    by_cases h : p.1 = n
    · simp [h, ih]
    · simp [h, ih, List.lookup_cons]
      exact ⟨fun e => h e.symm, fun a _ _ ha e => ha e.symm⟩

/-- How `_run_stage` meets an adopt failure: an oversized artifact is never repaired (only a
`RequirementsFormatError` is), so the stage is retried with the error as its complaint. -/
inductive Adopted where
  | adopted
  | stageRetried
  deriving Repr, DecidableEq

@[py_mirror "logic.workflows.staged.StagedWorkflow._run_stage"]
def adoptOutcome (put? : Option (List (String × String))) : Adopted :=
  match put? with
  | some _ => .adopted
  | none => .stageRetried

/-- DR-004: an oversized artifact is a stage failure (the stage is retried), and one that fits is
stored whole: never truncated. -/
@[dr_claim "DR-004.c5"]
theorem oversized_artifact_fails (max : Nat) (arts : List (String × String)) (n c : String) :
    (c.length > max → adoptOutcome (put max arts n c) = .stageRetried) ∧
    (∀ arts', put max arts n c = some arts' → arts'.lookup n = some c) := by
  constructor
  · intro h; simp [put, h, adoptOutcome]
  · intro arts' h
    unfold put at h
    split at h
    · simp at h
    · simp at h; subst h
      rw [List.lookup_append, lookup_filter_ne]
      simp

structure Attempt where
  stage : String
  number : Nat
  feedback : String
  deriving Repr, DecidableEq

def wordsAux : List Char → List Char → List (List Char)
  | [], cur => if cur = [] then [] else [cur.reverse]
  | c :: cs, cur =>
    if ws c then (if cur = [] then wordsAux cs [] else cur.reverse :: wordsAux cs [])
    else wordsAux cs (c :: cur)

/-- `" ".join(text.split())`. -/
def normSpaces (cs : List Char) : List Char := List.intercalate [' '] (wordsAux cs [])

/-- `_MAX_RETRY_DIGEST`, `_MAX_RETRY_FEEDBACK_CHARS`. -/
def maxDigest : Nat := 3
def maxFeedback : Nat := 400

/-- `RequestMemory.record_attempt`. -/
@[py_mirror "logic.common.memory.RequestMemory.record_attempt"
  "logic.common.memory.RequestMemory.retry_digest"]
def recordAttempt (as : List Attempt) (stage feedback : String) : List Attempt :=
  let n := (as.filter (·.stage == stage)).length + 1
  let l := as ++ [⟨stage, n, String.ofList ((normSpaces feedback.toList).take maxFeedback)⟩]
  l.drop (l.length - maxDigest)

def recordAll (as : List Attempt) : List (String × String) → List Attempt
  | [] => as
  | (s, f) :: rest => recordAll (recordAttempt as s f) rest

/-- DR-004: the retry digest is small and bounded: at most three attempts, each with at most 400
characters of feedback. -/
@[dr_claim "DR-004.c11"]
theorem digest_bounded (as : List Attempt) (s f : String)
    (h : ∀ a ∈ as, a.feedback.length ≤ maxFeedback) :
    (recordAttempt as s f).length ≤ maxDigest ∧
    ∀ a ∈ recordAttempt as s f, a.feedback.length ≤ maxFeedback := by
  constructor
  · simp [recordAttempt, maxDigest]; omega
  · intro a ha
    simp only [recordAttempt] at ha
    have := List.mem_of_mem_drop ha
    simp only [List.mem_append, List.mem_singleton] at this
    rcases this with h1 | h1
    · exact h a h1
    · subst h1; simp [String.length_ofList]; omega

/-- DR-004: the digest keeps "attempt count plus a short feedback summary per recent attempt".
The count is taken over the attempts still kept, so it stops at four: five attempts at Execute
are reported as attempts 3, 4 and 4. -/
@[dr_refutes "DR-004.c9" 28]
theorem attempt_count_saturates :
    (recordAll [] [("execute", "a"), ("execute", "b"), ("execute", "c"), ("execute", "d"),
      ("execute", "e")]).map (·.number) = [3, 4, 4] := by
  decide +kernel

/-! ### Tool output in Validate's input -/

/-- The fenced block of `commands_section` (its heading and note are constant text before it). -/
@[py_mirror "logic.workflows.run_changes.commands_section"]
def commandsBody (cmds : List (String × String)) : String :=
  "```\n" ++ String.intercalate "\n\n"
    (cmds.map fun (c, o) => "$ " ++ c ++ "\n" ++ String.ofList (rstripList o.toList)) ++ "\n```"

end AutoSE.AgentLoop
