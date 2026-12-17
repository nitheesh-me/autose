/-
The shared agent loop: `BaseAgent._iterate` (`src/logic/common/agent.py`), as a transition system
over an *oracle* of model replies, in the style of `Staged.lean`.

Each oracle element is what one model request returned: a completion (content, tool calls,
finish reason, reasoning), a `MalformedToolCallError`, or any other `InferenceError`.

Modelled as written:
* the round cap (`max_tool_rounds`, unlimited by default) checked before each round, counting
  every round except those whose reply was malformed (#124);
* the malformed-tool-call retry (`_MAX_MALFORMED_TOOL_CALLS = 3`, DR-039);
* the silent-turn nudge (`max_empty_turn_nudges`, default 2, DR-019), chosen by whether any tool
  result has been recorded, and the no-change nudge of a `requires_changes` stage (at most 3);
* the final stop reason (`_final_stop_reason`) and the answer `completion.content or
  memory.last_content`;
* the no-progress guard (`_MAX_STALLED_ROUNDS = 6`) and the one forced answer without tools.

Abstracted:
* a completion is the one `_recover_text_tool_call` returns (a call written as prose is already a
  call with empty content);
* whether a round taught the model anything new (`progressed`, computed from result digests) is an
  oracle annotation on the completion; the DR-070 repeated-write stop and the context-thrashing
  diagnosis are folded into it (both end as `stalled` here);
* cancellation (DR-030) is not modelled: it is covered by `Staged.lean`'s oracle;
* message text is abstracted: a nudge is named by which notice it carries.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude

namespace AutoSE.AgentLoop

/-- `not text.strip()`: only Python whitespace (`str.isspace`, `Py.Str.isSpaceChar`). -/
def blank (s : String) : Bool := s.toList.all Py.Str.isSpaceChar

/-- One tool call of a round, with what running it did. -/
structure Call where
  name : String := "read_file"
  result : String := ""
  /-- A `write_file`/`edit_file` that succeeded (counts toward `changes_made`). -/
  wrote : Bool := false
  deriving Repr, DecidableEq, Inhabited

/-- `CompletionResult`, plus the world's `progressed` verdict for its tool round. -/
structure Completion where
  content : String := ""
  calls : List Call := []
  finish : String := ""
  reasoning : String := ""
  progress : Bool := true
  deriving Repr, DecidableEq, Inhabited

/-- `CompletionResult.is_empty`. -/
def Completion.isEmpty (c : Completion) : Bool := blank c.content && c.calls.isEmpty

inductive Reply where
  | ok (c : Completion)
  | malformed
  | failed
  deriving Repr, DecidableEq, Inhabited

inductive Notice where
  | afterTools | beforeTools | noChanges | malformed | forced
  deriving Repr, DecidableEq

inductive Msg where
  | system (s : String)
  | ctx (s : String)
  | user (s : String)
  | nudge (n : Notice)
  | assistant (content : String) (calls : List String)
  | tool (s : String)
  deriving Repr, DecidableEq

inductive Event where
  /-- `agent_nudged` for a silent turn, with `gathered_evidence`. -/
  | nudged (gathered : Bool)
  /-- `agent_nudged` "asked to make the changes; none were made". -/
  | changeNudged
  /-- `agent_nudged` "asked for the final answer with tools disabled". -/
  | forcedNudged
  | toolCallMalformed (round attempt : Nat)
  | stalled
  | roundCap
  | reasoning (s : String)
  | reasoningDelta (s : String)
  /-- `stream_resent`: a stream dropped after text was shown and is sent again (#22). -/
  | streamResent
  deriving Repr, DecidableEq

def Event.isNudge : Event → Bool
  | .nudged _ | .changeNudged | .forcedNudged => true
  | _ => false

/-- `AgentMemory`. -/
structure Mem where
  msgs : List Msg := []
  rounds : Nat := 0
  toolCalls : Nat := 0
  lastContent : String := ""
  deriving Repr, DecidableEq

/-- `AgentMemory.add_assistant(completion.to_message())`. -/
def Mem.addAssistant (m : Mem) (c : Completion) : Mem :=
  { m with msgs := m.msgs ++ [.assistant c.content (c.calls.map (·.name))],
           lastContent := if blank c.content then m.lastContent else c.content }

def Mem.addToolResults (m : Mem) (cs : List Call) : Mem :=
  { m with msgs := m.msgs ++ cs.map (fun c => .tool c.result),
           toolCalls := m.toolCalls + cs.length }

def Mem.addNudge (m : Mem) (n : Notice) : Mem := { m with msgs := m.msgs ++ [.nudge n] }

inductive Stop where
  | answered | emptyAnswer | outputBudgetExhausted | stalled | roundCap
  deriving Repr, DecidableEq

structure Result where
  content : String
  stop : Stop
  deriving Repr, DecidableEq

inductive End where
  | result (r : Result)
  /-- The exception escapes the call; `true` for `MalformedToolCallError`. -/
  | raised (malformed : Bool)
  | outOfOracle
  deriving Repr, DecidableEq

structure Cfg where
  /-- `max_empty_turn_nudges`; `none` is unlimited. -/
  maxNudges : Option Nat := some 2
  requiresChanges : Bool := false
  /-- `max_tool_rounds`; `none` is unlimited (DR-030). -/
  maxRounds : Option Nat := none
  tools : List String := ["read_file"]
  stream : Bool := false
  /-- The code before #124, which counted a round whose reply was malformed against
  `max_tool_rounds`. Kept only for the "before" witness; `false` is the code as written. -/
  malformedCounts : Bool := false
  /-- The code before #21, which gave an empty turn the "make the changes" nudge after DR-019's
  two. Kept only for the "before" witness; `false` is the code as written. -/
  emptyChangeNudge : Bool := false

structure St where
  mem : Mem := {}
  /-- Rounds counted against `max_tool_rounds` (`counted_rounds`). -/
  iters : Nat := 0
  nudges : Nat := 0
  changes : Nat := 0
  changeNudges : Nat := 0
  stalled : Nat := 0
  malformed : Nat := 0
  events : List Event := []
  /-- The tool list sent with each model request, in order (`none`: no tools offered). -/
  requests : List (Option (List String)) := []
  deriving Repr

/-- `_MAX_MALFORMED_TOOL_CALLS`, `_MAX_STALLED_ROUNDS`, `_MAX_NO_CHANGE_NUDGES`. -/
def maxMalformed : Nat := 3
def maxStalled : Nat := 6
def maxChangeNudges : Nat := 3

def capHit (cfg : Cfg) (iters : Nat) : Bool :=
  match cfg.maxRounds with
  | none => false
  | some m => decide (iters ≥ m)

/-- `max_empty_turn_nudges is None or nudges < max_empty_turn_nudges`. -/
def mayNudge (cfg : Cfg) (n : Nat) : Bool :=
  match cfg.maxNudges with
  | none => true
  | some k => decide (n < k)

/-- `BaseAgent._final_stop_reason`. -/
@[py_mirror "logic.common.agent.BaseAgent._final_stop_reason"]
def finalStop (c : Completion) (m : Mem) : Stop :=
  if c.isEmpty && c.finish == "length" then .outputBudgetExhausted
  else if c.isEmpty && m.lastContent == "" then .emptyAnswer
  else .answered

/-- `out_of_room`: a silent turn cut off by the output cap. It is not nudged (since #20). -/
def Completion.outOfRoom (c : Completion) : Bool := c.isEmpty && c.finish == "length"

/-- What one round decides. -/
inductive Step where
  | next (s : St)
  | stop (e : End) (s : St)
  /-- Stalled: one forced answer without tools follows. -/
  | force (s : St)

/-- The top of a round: `memory.begin_round()` and the request it sends. -/
def begin (cfg : Cfg) (s : St) : St :=
  { s with iters := s.iters + 1, mem := { s.mem with rounds := s.mem.rounds + 1 },
           requests := s.requests ++ [some cfg.tools] }

/-- The body of one round of `_iterate`, after the request returned `r`. -/
def step (cfg : Cfg) (r : Reply) (s : St) : Step :=
  match r with
  | .failed => .stop (.raised false) s
  | .malformed =>
    if s.malformed ≥ maxMalformed then .stop (.raised true) s else
    let k := s.malformed + 1
    -- `counted_rounds -= 1` (#124): the round the reply was malformed in is not counted.
    .next { s with malformed := k, mem := s.mem.addNudge .malformed,
                   iters := if cfg.malformedCounts then s.iters else s.iters - 1,
                   events := s.events ++ [.toolCallMalformed s.mem.rounds k] }
  | .ok c =>
    -- The limit is on malformed replies in a row: one the runtime could read starts it again.
    let s := { s with malformed := 0 }
    let s := if c.reasoning != "" && !cfg.stream
      then { s with events := s.events ++ [.reasoning c.reasoning] } else s
    if c.calls.isEmpty then
      if c.isEmpty && !c.outOfRoom && s.mem.lastContent == "" && mayNudge cfg s.nudges then
        let g := decide (s.mem.toolCalls > 0)
        .next { s with nudges := s.nudges + 1,
                       mem := s.mem.addNudge (if g then .afterTools else .beforeTools),
                       events := s.events ++ [.nudged g] }
      else if cfg.requiresChanges && !c.outOfRoom && (cfg.emptyChangeNudge || !c.isEmpty) &&
          s.changes == 0 && decide (s.changeNudges < maxChangeNudges) then
        let m := if c.content != "" then s.mem.addAssistant c else s.mem
        .next { s with changeNudges := s.changeNudges + 1, mem := m.addNudge .noChanges,
                       events := s.events ++ [.changeNudged] }
      else
        .stop (.result ⟨if blank c.content then s.mem.lastContent else c.content,
                        finalStop c s.mem⟩) s
    else
      let s := { s with mem := (s.mem.addAssistant c).addToolResults c.calls,
                        changes := s.changes + (c.calls.filter (fun (x : Call) => x.wrote)).length }
      if c.progress then .next { s with stalled := 0 } else
      let k := s.stalled + 1
      if k < maxStalled then .next { s with stalled := k } else
      .force { s with stalled := k, events := s.events ++ [Event.stalled] }

/-- `_answer_without_tools`: the forced answer, then the call ends either way. Its
`agent_nudged` is emitted before the request (#79), so a reply that raises, or a request the
oracle has no reply for, still follows it. -/
@[py_mirror "logic.common.agent.BaseAgent._answer_without_tools"]
def forced : List Reply → St → End × St
  | [], s => (.outOfOracle, { s with events := s.events ++ [.forcedNudged] })
  | r :: _, s =>
    let s := { s with mem := s.mem.addNudge .forced, requests := s.requests ++ [none],
                      events := s.events ++ [.forcedNudged] }
    match r with
    | .ok c =>
      if c.outOfRoom then (.result ⟨s.mem.lastContent, .outputBudgetExhausted⟩, s)
      else if !c.calls.isEmpty || blank c.content then (.result ⟨s.mem.lastContent, .stalled⟩, s)
      else (.result ⟨c.content, .answered⟩, { s with mem := s.mem.addAssistant c })
    | .malformed => (.raised true, s)
    | .failed => (.raised false, s)

/-- `BaseAgent._iterate`. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate" "logic.common.agent.BaseAgent.run"]
def iterate (cfg : Cfg) : List Reply → St → End × St
  | [], s =>
    if capHit cfg s.iters then
      (.result ⟨s.mem.lastContent, .roundCap⟩, { s with events := s.events ++ [.roundCap] })
    else (.outOfOracle, s)
  | r :: rs, s =>
    if capHit cfg s.iters then
      (.result ⟨s.mem.lastContent, .roundCap⟩, { s with events := s.events ++ [.roundCap] })
    else
      match step cfg r (begin cfg s) with
      | .next s => iterate cfg rs s
      | .stop e s => (e, s)
      | .force s => forced rs s

/-- A call's memory as `memory.seed(...)` and the first `add_user` leave it. -/
def start (system : String) (ctx : List String) (firstUser : String) : St :=
  { mem := { msgs := [.system system] ++ ctx.map .ctx ++ [.user firstUser] } }

/-- `BaseAgent.run`: a fresh `AgentMemory` every call. -/
def run (cfg : Cfg) (system : String) (ctx : List String) (firstUser : String)
    (oracle : List Reply) : End × St :=
  iterate cfg oracle (start system ctx firstUser)

def nudgeCount (s : St) : Nat := (s.events.filter Event.isNudge).length

/-! ### DR-019: nudging a silent turn -/

/-- DR-019: a silent turn with nothing drafted is answered, within the same call, by one appended
user turn; every message already gathered is kept, the loop continues, and the call has produced
nothing to inherit (`last_content` is empty). The appended turn is the "do not call any more tools,
write the answer" notice after a tool call, and the "start: read what you need" notice before any.
The `agent_nudged` event is emitted with it. A turn stopped by the output cap is the exception
(DR-019's amendment, #20; `out_of_room_ends_the_call`). -/
@[dr_claim "DR-019.c1" "DR-019.c2" "DR-019.c3" "DR-019.c5" "DR-019.c7"]
theorem silent_turn_nudged (cfg : Cfg) (c : Completion) (s : St)
    (hc : c.calls = []) (he : blank c.content = true) (hf : c.finish ≠ "length")
    (hl : s.mem.lastContent = "") (hn : mayNudge cfg s.nudges = true) :
    ∃ s', step cfg (.ok c) s = .next s' ∧
      s'.mem = s.mem.addNudge (if s.mem.toolCalls > 0 then .afterTools else .beforeTools) ∧
      s'.nudges = s.nudges + 1 ∧ s'.mem.lastContent = "" ∧
      s'.events.getLast? = some (.nudged (decide (s.mem.toolCalls > 0))) := by
  unfold step
  by_cases hr : (c.reasoning != "" && !cfg.stream) = true <;>
    simp [hr, hc, Completion.isEmpty, Completion.outOfRoom, he, hf, hl, hn, Mem.addNudge]

/-- The #21 witness before the fix, untagged: in the Execute stage (`requires_changes`) a model
that stayed silent was nudged five times, not two: after the two silent-turn nudges came three
"make the changes" nudges, and only the sixth silent turn ended the call. -/
theorem execute_silent_nudged_five_times_before :
    let r := iterate { requiresChanges := true, emptyChangeNudge := true }
      (List.replicate 6 (.ok {})) {}
    r.1 = .result ⟨"", .emptyAnswer⟩ ∧ nudgeCount r.2 = 5 ∧ r.2.requests.length = 6 := by
  decide +kernel

/-- An empty turn never gets the "make the changes" nudge: whatever the state, the step on an
empty reply adds no `changeNudged` event. -/
theorem empty_turn_no_change_nudge (cfg : Cfg) (s : St) (c : Completion)
    (he : c.isEmpty = true) (hc : cfg.emptyChangeNudge = false) (s' : St)
    (h : step cfg (.ok c) s = .next s') : Event.changeNudged ∉ s'.events.drop s.events.length := by
  have hcalls : c.calls = [] := by
    simp only [Completion.isEmpty, Bool.and_eq_true, List.isEmpty_iff] at he; exact he.2
  unfold step at h
  by_cases hr : (c.reasoning != "" && !cfg.stream) = true <;> simp only [hr] at h <;>
    simp only [hcalls, List.isEmpty_nil, ↓reduceIte, he, hc] at h <;>
    split at h <;> (try split at h) <;> simp_all <;> subst_vars <;> (try simp_all)

/-- DR-019: "This is bounded at two nudges per agent call by default. After that the call ends
with its existing `empty_answer` outcome". On a model that never says anything, in a stage that
need not change files and in one that must (Execute), the call is nudged twice and ends
`empty_answer` on the third request; and no empty turn gets the "make the changes" nudge. -/
@[dr_claim "DR-019.c4"]
theorem silent_nudged_twice_everywhere :
    (∀ rc ∈ [false, true],
      let r := iterate { requiresChanges := rc } (List.replicate 8 (.ok {})) {}
      r.1 = .result ⟨"", .emptyAnswer⟩ ∧ nudgeCount r.2 = 2 ∧ r.2.requests.length = 3) ∧
    (∀ (cfg : Cfg) (s : St) (c : Completion) (s' : St), c.isEmpty = true →
      cfg.emptyChangeNudge = false → step cfg (.ok c) s = .next s' →
      Event.changeNudged ∉ s'.events.drop s.events.length) :=
  ⟨by decide +kernel, fun cfg s c s' he hc h => empty_turn_no_change_nudge cfg s c he hc s' h⟩

/-- The default bound does hold for a stage that need not change files. -/
theorem plain_silent_nudged_twice :
    let r := iterate {} (List.replicate 3 (.ok {})) {}
    r.1 = .result ⟨"", .emptyAnswer⟩ ∧ nudgeCount r.2 = 2 := by
  decide +kernel

/-- DR-019: "A turn stopped by the output cap (`finish_reason: "length"`) gets the distinct
outcome `output_budget_exhausted` rather than `empty_answer`". Fixed by nitheesh-me/autose#20: in
any state, draft or not, nudges left or not, a turn with no text and no tool call stopped by the
output cap ends the call `output_budget_exhausted` in that round, carrying the draft (if any) as
its text. It is not nudged: "asking again will fail the same way" (DR-019's amendment). -/
@[dr_claim "DR-019.c6" "DR-019.c8"]
theorem out_of_room_ends_the_call (cfg : Cfg) (c : Completion) (s : St) (hc : c.calls = [])
    (hb : blank c.content = true) (hl : c.finish = "length") :
    ∃ s', step cfg (.ok c) s = .stop (.result ⟨s.mem.lastContent, .outputBudgetExhausted⟩) s' := by
  unfold step
  by_cases hr : (c.reasoning != "" && !cfg.stream) = true <;>
    simp [hr, hc, hb, hl, Completion.isEmpty, Completion.outOfRoom, finalStop]

/-- DR-019.c6 and c8 for the other place a turn can end the call: the answer asked for without
tools after a stall. Cut off by the output cap with no text, it ends `output_budget_exhausted`,
not `stalled` (round 1 of the #20 review). -/
@[dr_claim "DR-019.c6" "DR-019.c8"]
theorem forced_out_of_room_reported (c : Completion) (rs : List Reply) (s : St)
    (hb : blank c.content = true) (hc : c.calls = []) (hl : c.finish = "length") :
    (forced (.ok c :: rs) s).1 = .result ⟨s.mem.lastContent, .outputBudgetExhausted⟩ := by
  simp [forced, Completion.outOfRoom, Completion.isEmpty, hb, hc, hl, Mem.addNudge]

/-- The #20 witness, now: after a draft, a silent turn cut off by the cap is reported, with the
draft as its text. -/
theorem length_after_draft_is_reported :
    (iterate {} [.ok { content := "Let me look.", calls := [{}] }, .ok { finish := "length" }] {}).1
      = .result ⟨"Let me look.", .outputBudgetExhausted⟩ := by
  decide +kernel

/-- With nothing drafted, a silent `length` turn ends the call at once rather than being nudged. -/
theorem length_turn_is_not_nudged :
    let r := iterate {} [.ok { finish := "length" }, .ok {}, .ok {}] {}
    r.1 = .result ⟨"", .outputBudgetExhausted⟩ ∧ nudgeCount r.2 = 0 := by
  decide +kernel

/-! ### DR-016: an empty turn is reported, not disguised -/

/-- What `add_assistant` keeps: `last_content` is empty or holds some non-blank text. -/
def Mem.Clean (m : Mem) : Prop := blank m.lastContent = true → m.lastContent = ""

/-- What one round may leave: memory still `Clean`, or a call that, if it ends `answered`, ends
with non-blank content. -/
def Good : Step → Prop
  | .next s | .force s => s.mem.Clean
  | .stop (.result r) _ => r.stop = .answered → blank r.content = false
  | .stop _ _ => True

theorem step_good (cfg : Cfg) (r : Reply) (s : St) (h : s.mem.Clean) : Good (step cfg r s) := by
  unfold step
  cases r with
  | failed => simp [Good]
  | malformed =>
    by_cases hm : maxMalformed ≤ s.malformed
    · simp [hm, Good]
    · simp only [hm, if_false, Good, Mem.addNudge]; exact h
  | ok c =>
    by_cases hb : blank c.content = true <;>
    · simp only [finalStop]
      repeat' split
      all_goals (simp_all [Good, Mem.addNudge, Mem.addToolResults, Mem.Clean, Mem.addAssistant,
        Completion.isEmpty] <;> exact h)

/-- DR-016: "A turn with no answer text and no tool call gets the distinct stop reason
`empty_answer` rather than being reported as a successful blank response". Fixed by
nitheesh-me/autose#19: whatever the replies, a call that ends `answered` has non-blank content;
a blank last turn answers with an earlier round's draft, and with none it is `empty_answer` (or
`output_budget_exhausted`). -/
@[dr_claim "DR-016.c4"]
theorem answered_is_not_blank (cfg : Cfg) :
    ∀ (rs : List Reply) (s : St) (t : String), s.mem.Clean →
      (iterate cfg rs s).1 = .result ⟨t, .answered⟩ → blank t = false := by
  intro rs
  induction rs with
  | nil => intro s t _ h; simp only [iterate] at h; split at h <;> simp at h
  | cons r rs ih =>
    intro s t hc h
    simp only [iterate] at h
    split at h
    · simp at h
    · have g := step_good cfg r (begin cfg s) hc
      split at h <;> rename_i e <;> rw [e] at g
      · exact ih _ t g h
      · simp only at h; subst h; exact g rfl
      · rename_i s'
        cases rs with
        | nil => simp [forced] at h
        | cons r' _ =>
          cases r' <;> simp only [forced] at h
          · repeat' split at h
            all_goals first
              | (simp at h; done)
              | (simp only [End.result.injEq, Result.mk.injEq] at h
                 obtain ⟨ht, _⟩ := h; subst ht; simp_all)
          all_goals simp at h

/-- A fresh call starts `Clean`. -/
theorem start_clean (system : String) (ctx : List String) (u : String) :
    (start system ctx u).mem.Clean := by
  simp [start, Mem.Clean]

/-- `answered_is_not_blank` for a whole call from a fresh memory (`BaseAgent.run`). -/
theorem run_answered_is_not_blank (cfg : Cfg) (system : String) (ctx : List String) (u : String)
    (oracle : List Reply) (t : String) (h : (run cfg system ctx u oracle).1 = .result ⟨t, .answered⟩) :
    blank t = false :=
  answered_is_not_blank cfg oracle _ t (start_clean system ctx u) h

/-- The #19 witness, now: a turn of just `"\n"` after a draft answers with the draft. -/
theorem blank_turn_answers_with_draft :
    (iterate {} [.ok { content := "Let me look.", calls := [{}] }, .ok { content := "\n" }] {}).1
      = .result ⟨"Let me look.", .answered⟩ := by
  decide +kernel

/-- With nothing drafted, a blank turn is `empty_answer`, its content empty, not `"\n"`. -/
theorem blank_turn_without_draft_is_empty_answer :
    (iterate {} [.ok { content := "\n" }, .ok { content := "\n" }, .ok { content := "\n" }] {}).1
      = .result ⟨"", .emptyAnswer⟩ := by
  decide +kernel

/-! ### DR-039: a malformed tool call is retried in the call -/

/-- DR-039: a `MalformedToolCallError` adds a user message saying what could not be parsed, emits
`tool_call_malformed` with the round and the attempt, and runs the next round of the same call,
keeping everything gathered. -/
@[dr_claim "DR-039.c2"]
theorem malformed_retried (cfg : Cfg) (s : St) (h : s.malformed < maxMalformed) :
    step cfg .malformed s =
      Step.next { s with malformed := s.malformed + 1, mem := s.mem.addNudge .malformed,
                         iters := if cfg.malformedCounts then s.iters else s.iters - 1,
                         events := s.events ++ [.toolCallMalformed s.mem.rounds (s.malformed + 1)] } := by
  simp [step, Nat.not_le.mpr h]

/-- DR-039 (amended): "a reply the runtime could read starts the count again": whatever such a
reply leads to, the next round has all three retries. -/
@[dr_claim "DR-039.c16"]
theorem readable_reply_resets_malformed (cfg : Cfg) (c : Completion) (s s' : St)
    (h : step cfg (.ok c) s = .next s') : s'.malformed = 0 := by
  unfold step at h
  simp only at h
  repeat' split at h
  all_goals first
    | (cases h; rfl)
    | (simp at h; done)
    | (simp only [Step.next.injEq] at h; subst h; rfl)

/-- DR-039: at most three retries in a row; the fourth malformed call in a row re-raises. -/
@[dr_claim "DR-039.c3"]
theorem malformed_bounded (cfg : Cfg) (s s' : St) :
    (step cfg .malformed s = .next s' → s.malformed < maxMalformed ∧ s'.malformed = s.malformed + 1)
    ∧ (s.malformed = maxMalformed → step cfg .malformed s = .stop (.raised true) s) := by
  constructor
  · intro h
    simp only [step] at h
    split at h
    · simp at h
    · rename_i hm
      injection h with h; subst h
      exact ⟨by simp [maxMalformed] at hm ⊢; omega, rfl⟩
  · intro h; simp [step, h]

theorem fourth_malformed_raises :
    let r := iterate {} (List.replicate 4 .malformed) {}
    r.1 = .raised true ∧ r.2.requests.length = 4 ∧
      r.2.events = [.toolCallMalformed 1 1, .toolCallMalformed 2 2, .toolCallMalformed 3 3] := by
  decide +kernel

/-- DR-039: any other inference error (an unreachable server, a rejected key) is not retried by
the loop: it ends the call at once, with no further request. -/
@[dr_claim "DR-039.c4"]
theorem other_error_not_retried (cfg : Cfg) (s : St) :
    step cfg .failed s = .stop (.raised false) s := rfl

/-! ### DR-004: a fresh `AgentMemory` per call -/

/-- Fact table: the functions that construct an `AgentMemory` (`AgentMemory()` calls in `src/`). -/
def agentMemorySites : List String := ["logic.common.agent.BaseAgent._iterate"]

/-- Fact table: attributes of `self` assigned an `AgentMemory` anywhere in `src/`. -/
def agentMemoryAttributes : List String := []

/-- DR-004: every call starts from `seed` + its first user message, whatever earlier calls (a
failed attempt of the same stage) did: `run` takes no state but its arguments. Together with
`agentMemorySites` (checked against the source by `test_differential_agentloop.py`): the only
`AgentMemory()` is a local of `_iterate`, never stored on the agent. -/
@[dr_claim "DR-004.c2"]
theorem fresh_memory_per_call (cfg : Cfg) (sys : String) (ctx : List String) (u : String)
    (later : List Reply) :
    run cfg sys ctx u later = iterate cfg later (start sys ctx u) ∧
    (start sys ctx u).mem.lastContent = "" ∧ (start sys ctx u).mem.toolCalls = 0 ∧
    agentMemorySites = ["logic.common.agent.BaseAgent._iterate"] ∧
    agentMemoryAttributes = [] := by
  simp [run, start, agentMemorySites, agentMemoryAttributes]

/-- DR-039: after a malformed reply (with retries left) the loop "runs the next round in the same
call — keeping everything the stage has gathered". Fixed by nitheesh-me/autose#124: the round the
reply was malformed in is not counted against `max_tool_rounds`, so whenever that round was
allowed, the next one is too. Its state is the one the round began with, plus the retry message:
same rounds counted, same memory but for the appended notice, one more retry used. -/
@[dr_claim "DR-039.c14"]
theorem malformed_round_not_counted (cfg : Cfg) (hc : cfg.malformedCounts = false) (s : St)
    (hm : s.malformed < maxMalformed) (hcap : capHit cfg s.iters = false)
    (r : Reply) (rs : List Reply) :
    ∃ s', iterate cfg (.malformed :: r :: rs) s = iterate cfg (r :: rs) s' ∧
      capHit cfg s'.iters = false ∧ s'.iters = s.iters ∧
      s'.mem = (begin cfg s).mem.addNudge .malformed ∧ s'.malformed = s.malformed + 1 := by
  refine ⟨{ begin cfg s with
      malformed := s.malformed + 1, mem := (begin cfg s).mem.addNudge .malformed, iters := s.iters,
      events := (begin cfg s).events ++
        [.toolCallMalformed (begin cfg s).mem.rounds (s.malformed + 1)] },
    ?_, hcap, rfl, rfl, rfl⟩
  conv => lhs; unfold iterate
  simp only [hcap, Bool.false_eq_true, ↓reduceIte]
  rw [malformed_retried cfg (begin cfg s) (by simpa [begin] using hm)]
  simp [hc, begin]

/-- The #124 witness, now: with `max_tool_rounds: 1` and round 1's reply malformed, the model is
asked again and the second request answers. -/
theorem malformed_in_last_round_asked_again :
    let r := iterate { maxRounds := some 1 } [.malformed, .ok { content := "Fixed." }] {}
    r.1 = .result ⟨"Fixed.", .answered⟩ ∧ r.2.requests.length = 2 ∧
      r.2.events = [.toolCallMalformed 1 1] := by
  decide +kernel

/-- Rounds that came back whole still count: with `max_tool_rounds: 1`, a malformed reply, then a
tool round, the cap ends the call before a third request. -/
theorem round_cap_counts_rounds_that_came_back :
    let r := iterate { maxRounds := some 1 } [.malformed, .ok { calls := [{}] }, .ok { content := "x" }] {}
    r.1 = .result ⟨"", .roundCap⟩ ∧ r.2.requests.length = 2 := by
  decide +kernel

/-- Before the fix, this witness refuted DR-039.c14 (#124), on the code as it was
(`malformedCounts`): with a round limit (`max_tool_rounds: 1`) whose last round's reply is
malformed, `tool_call_malformed` is emitted (attempt 1) and the round cap then ends the call: one
request in all, and the reply the oracle holds next is never asked for. -/
theorem malformed_in_last_round_not_asked_again :
    let r := iterate { maxRounds := some 1, malformedCounts := true }
      [.malformed, .ok { content := "Fixed." }] {}
    r.1 = .result ⟨"", .roundCap⟩ ∧ r.2.requests.length = 1 ∧
      r.2.events = [.toolCallMalformed 1 1, .roundCap] := by
  decide +kernel

end AutoSE.AgentLoop
