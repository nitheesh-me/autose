/-
A streamed reply stopped for repeating itself (DR-084.2), or any reply DR-039 retries, against
DR-014's promise that the text the user sees is the text of the turn the loop acted on.

Built from mirrors that already exist: `SmallModels.stopsAt` (where the OpenAI-compatible reader
raises `MalformedToolCallError`), `streamRound` (what `BaseAgent._stream_round` hands the Adapter:
the content of every chunk yielded before the raise), and `step` / `iterate` (DR-039's retry: the
loop asks again and acts on the next generation). Nothing in the loop withdraws text already
yielded.

`screen` puts the two channels an Adapter receives on one list, in the order `_iterate` produces
them: a round's streamed text, then the `tool_call_malformed` event when the round is retried. The
terminal prints a line for that event saying the reply was discarded (`ActivityIndicator.
_on_tool_call_malformed`, #110); the terminal itself is not modelled. Reasoning deltas and the
other events are left out.
-/
import AutoSEModel.Trace
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Stream
import AutoSEModel.SmallModels.Claims

namespace AutoSE.AgentLoop.StoppedReply
open AutoSE.AgentLoop

/-- One item an Adapter receives while a streaming call runs. -/
inductive Shown where
  /-- A content delta `_stream_round` yielded. -/
  | text (s : String)
  /-- `tool_call_malformed` (round, attempt): the reply above is discarded and asked again. -/
  | discarded (round attempt : Nat)
  deriving Repr, DecidableEq

/-- One streamed round: the chunks the reader yielded before it ended, and how it ended. A round
stopped part-way (`.malformed`) yielded text and no terminal chunk. -/
structure Round where
  chunks : List Chunk
  reply : Reply

/-- The `tool_call_malformed` events a step added. -/
def marks (before after : St) : List Shown :=
  (after.events.drop before.events.length).filterMap fun e => match e with
    | .toolCallMalformed r k => some (.discarded r k)
    | _ => none

/-- `BaseAgent._iterate` with `stream=True`, as the Adapter receives it: each round's text, then
the events its step emitted, then the next round. Returns how the call ended, as `iterate`. -/
def screen (cfg : Cfg) : List Round → St → List Shown × End
  | [], s => ([], (iterate cfg [] s).1)
  | r :: rs, s =>
    if capHit cfg s.iters then ([], (iterate cfg (r.reply :: rs.map (·.reply)) s).1) else
    let b := begin cfg s
    let shown := (streamRound r.chunks).1.map Shown.text
    match step cfg r.reply b with
    | .next s' => let rest := screen cfg rs s'; (shown ++ marks b s' ++ rest.1, rest.2)
    | .stop e s' => (shown ++ marks b s', e)
    | .force s' => (shown ++ marks b s', (forced (rs.map (·.reply)) s').1)

/-- `screen` ends the call exactly as `iterate` does on the same replies. -/
theorem screen_end (cfg : Cfg) (rs : List Round) (s : St) :
    (screen cfg rs s).2 = (iterate cfg (rs.map (·.reply)) s).1 := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rs ih =>
    simp only [screen, List.map_cons]
    by_cases hc : capHit cfg s.iters = true
    · simp [hc]
    · simp only [hc, Bool.false_eq_true, ite_false, iterate]
      cases h : step cfg r.reply (begin cfg s) with
      | next s' => simp [ih]
      | stop e s' => simp
      | force s' => simp

def isMal : Event → Bool
  | .toolCallMalformed _ _ => true
  | _ => false

def stateOf : Step → St
  | .next s => s | .stop _ s => s | .force s => s

/-- A malformed reply that is retried adds exactly its `tool_call_malformed` event. -/
theorem step_malformed (cfg : Cfg) (s : St) (hm : s.malformed < maxMalformed) :
    step cfg .malformed s =
      .next { s with malformed := s.malformed + 1, mem := s.mem.addNudge .malformed,
                     iters := if cfg.malformedCounts then s.iters else s.iters - 1,
                     events := s.events ++ [.toolCallMalformed s.mem.rounds (s.malformed + 1)] } := by
  simp [step, Nat.not_le.mpr hm]

/-- DR-014 (amended, #110): "The `tool_call_malformed` event follows it before any text of the
next round". A round the loop retries shows its streamed text, then the event (whose line in the
terminal says the reply was discarded), and only then anything of the rounds after it. -/
@[dr_claim "DR-014.c6"]
theorem retried_round_marked (cfg : Cfg) (cs : List Chunk) (rs : List Round) (s : St)
    (hc : capHit cfg s.iters = false) (hm : s.malformed < maxMalformed) :
    ∃ s', (screen cfg (⟨cs, .malformed⟩ :: rs) s).1 =
      (contentsOf cs).map Shown.text ++ [.discarded (s.mem.rounds + 1) (s.malformed + 1)] ++
        (screen cfg rs s').1 := by
  have hb : (begin cfg s).malformed < maxMalformed := hm
  refine ⟨stateOf (step cfg .malformed (begin cfg s)), ?_⟩
  simp only [screen, hc, Bool.false_eq_true, ite_false, step_malformed cfg _ hb,
    (reasoning_deltas_are_events cs).2]
  simp [marks, begin, stateOf]

/-- A step on a completion only appends events, and none of them is `tool_call_malformed`. -/
theorem step_ok_events (cfg : Cfg) (c : Completion) (b : St) :
    ∃ es, (stateOf (step cfg (.ok c) b)).events = b.events ++ es ∧ es.all (fun e => !isMal e) := by
  unfold step
  generalize hs : (if (c.reasoning != "" && !cfg.stream) = true
      then { b with events := b.events ++ [.reasoning c.reasoning] } else b) = s1
  have h1 : ∃ es, s1.events = b.events ++ es ∧ es.all (fun e => !isMal e) := by
    subst hs; split
    · exact ⟨_, rfl, by simp [isMal]⟩
    · exact ⟨[], by simp, rfl⟩
  obtain ⟨es, he, ha⟩ := h1
  simp only
  repeat' split
  all_goals simp only [stateOf, List.append_assoc]
  all_goals first
    | exact ⟨es, rfl, ha⟩
    | exact ⟨_, rfl, by simp [isMal]⟩
    | exact ⟨[], by simp, rfl⟩

/-- So a step on a reply that is not malformed adds no line. -/
theorem marks_unretried (cfg : Cfg) (r : Reply) (b : St) (hr : r ≠ .malformed) :
    marks b (stateOf (step cfg r b)) = [] := by
  cases r with
  | malformed => exact absurd rfl hr
  | failed => simp [step, stateOf, marks]
  | ok c =>
    obtain ⟨es, he, ha⟩ := step_ok_events cfg c b
    rw [marks, he, List.drop_left, List.filterMap_eq_nil_iff]
    intro e he'
    have := List.all_eq_true.mp ha e he'
    cases e <;> simp_all [isMal]

/-- Rounds none of which is retried add no `tool_call_malformed` event, and every item they show
is text one of them streamed. -/
theorem unretried_unmarked (cfg : Cfg) (rs : List Round) (s : St)
    (h : ∀ r ∈ rs, r.reply ≠ .malformed) :
    ∀ x ∈ (screen cfg rs s).1, ∃ r ∈ rs, ∃ t ∈ contentsOf r.chunks, x = .text t := by
  induction rs generalizing s with
  | nil => simp [screen]
  | cons r rs ih =>
    have hr : r.reply ≠ .malformed := h r (by simp)
    have hmk := marks_unretried cfg r.reply (begin cfg s) hr
    intro x hx
    simp only [screen] at hx
    by_cases hc : capHit cfg s.iters = true
    · simp [hc] at hx
    · simp only [hc, Bool.false_eq_true, ite_false] at hx
      have htext : ∀ y ∈ (streamRound r.chunks).1.map Shown.text,
          ∃ r' ∈ r :: rs, ∃ t ∈ contentsOf r'.chunks, y = .text t := by
        intro y hy
        rw [(reasoning_deltas_are_events r.chunks).2] at hy
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hy
        exact ⟨r, by simp, t, ht, rfl⟩
      split at hx
      · rename_i s' hstep
        rw [hstep] at hmk
        simp only [stateOf] at hmk
        simp only [hmk, List.append_nil, List.mem_append] at hx
        rcases hx with hx | hx
        · exact htext x hx
        · obtain ⟨r', hr', t, ht, rfl⟩ := ih s' (fun q hq => h q (by simp [hq])) x hx
          exact ⟨r', by simp [hr'], t, ht, rfl⟩
      · rename_i e s' hstep
        rw [hstep] at hmk
        simp only [stateOf] at hmk
        simp only [hmk, List.append_nil] at hx
        exact htext x hx
      · rename_i s' hstep
        rw [hstep] at hmk
        simp only [stateOf] at hmk
        simp only [hmk, List.append_nil] at hx
        exact htext x hx

/-- DR-014 (amended, #110): "When no later reply is malformed, the text streamed after the last such line
comes only from the replies that followed it." A retried round followed by rounds none of which is
malformed: what follows its line is text those later rounds streamed, with no other line among it.
Whether the loop then acts on them is not claimed here: a `.failed` round raises (#22's path). A
fourth malformed reply is excluded by the hypothesis; it is not retried and gets no line. -/
@[dr_claim "DR-014.c7"]
theorem after_last_mark_from_later_rounds (cfg : Cfg) (cs : List Chunk) (rs : List Round) (s : St)
    (hc : capHit cfg s.iters = false) (hm : s.malformed < maxMalformed)
    (h : ∀ r ∈ rs, r.reply ≠ .malformed) :
    ∃ after, (screen cfg (⟨cs, .malformed⟩ :: rs) s).1 =
      (contentsOf cs).map Shown.text ++ [.discarded (s.mem.rounds + 1) (s.malformed + 1)] ++ after ∧
      ∀ x ∈ after, ∃ r ∈ rs, ∃ t ∈ contentsOf r.chunks, x = .text t := by
  obtain ⟨s', hs⟩ := retried_round_marked cfg cs rs s hc hm
  exact ⟨_, hs, unretried_unmarked cfg rs s' h⟩

/-- One repeated line of a runaway reply. -/
def line : String := "x1 = check(1)\n"

/-- Six 300-character chunks whose latest 1,500 characters compress below 12%. -/
def sizes : List (Nat × Bool) := List.replicate 6 (300, true)

/-- The chunks `stream` yielded before it raised: those before the chunk it stopped after. -/
def shown : List Chunk :=
  (List.replicate 6 ({ content := line } : Chunk)).take ((SmallModels.stopsAt sizes 0 0 0).getD 6)

/-- The #110 witness, kept as it was. It refuted DR-014.c3 as first written: a reply stopped for
repeating itself has already handed the Adapter four chunks of the runaway when the reader raises
after the fifth; DR-039's retry asks again, and the loop acts on the second generation, `"Use a
loop."`. That still holds: the text is not taken back. DR-014's amendment (#110) says what "the
text the user sees" means for it, and `repetition_stop_now_marked` shows the line that now
follows it. -/
theorem repetition_stop_leaves_discarded_text :
    let r := iterate { stream := true } [.malformed, .ok { content := "Use a loop.", finish := "stop" }] {}
    SmallModels.stopsAt sizes 0 0 0 = some 4 ∧
      (streamRound shown).1 = List.replicate 4 line ∧
      r.1 = .result ⟨"Use a loop.", .answered⟩ ∧
      r.2.events.any (fun e => match e with | .toolCallMalformed _ _ => true | _ => false) := by
  decide +kernel

/-- The #110 witness, now: the four runaway lines, then the line saying they were discarded
(round 1, attempt 1), then the answer the loop acted on, which is the call's result. -/
theorem repetition_stop_now_marked :
    screen { stream := true }
        [⟨shown, .malformed⟩,
         ⟨[{ content := "Use a loop." }, { result := some { content := "Use a loop.", finish := "stop" } }],
          .ok { content := "Use a loop.", finish := "stop" }⟩] {} =
      ((List.replicate 4 line).map Shown.text ++ [.discarded 1 1, .text "Use a loop."],
       .result ⟨"Use a loop.", .answered⟩) := by
  decide +kernel

end AutoSE.AgentLoop.StoppedReply
