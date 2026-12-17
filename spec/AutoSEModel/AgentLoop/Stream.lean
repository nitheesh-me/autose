/-
Streaming rounds and the reasoning channel (DR-014, DR-016, DR-020):

* `BaseAgent._stream_round` (`src/logic/common/agent.py`): what an Adapter is yielded, which
  events are emitted, and the completion the loop acts on;
* `OpenAICompatibleChatModel.stream` / `_normalise` and `_StreamAccumulator`
  (`src/logic/inference/openai_compatible.py`): tool-call stitching by `index`, the content
  channel, and the fallback when a stream drops part-way;
* `_ControlTokenFilter` (same file), over `List Char`;
* `_NativeAccumulator` (`src/logic/inference/ollama_chat.py`), the reasoning channel only;
* `_reasoning_of`, `CompletionResult.to_message`, and the `reasoning_effort` field of
  `_request_body`.
-/
import AutoSEModel.Trace
import AutoSEModel.AgentLoop.Loop

namespace AutoSE.AgentLoop

/-! ### `_stream_round` -/

/-- `StreamChunk`. `resent` marks a stream that dropped after text was shown and is being sent
again (#22). -/
structure Chunk where
  content : String := ""
  reasoning : String := ""
  result : Option Completion := none
  resent : Bool := false
  deriving Repr, DecidableEq

/-- One chunk folded into (yielded text, emitted events, the terminal result so far). -/
def absorbChunk (acc : List String × List Event × Option Completion) (ch : Chunk) :
    List String × List Event × Option Completion :=
  match ch.result with
  | some c => (acc.1, acc.2.1, some c)
  | none =>
    if ch.resent then (acc.1, acc.2.1 ++ [.streamResent], acc.2.2) else
    (acc.1 ++ (if ch.content = "" then [] else [ch.content]),
     acc.2.1 ++ (if ch.reasoning = "" then [] else [.reasoningDelta ch.reasoning]),
     acc.2.2)

/-- `BaseAgent._stream_round` (cancellation aside): content deltas are yielded, reasoning deltas
are emitted as `agent_reasoning_delta`, a `resent` chunk as `stream_resent`, and a stream with
no terminal chunk yields `CompletionResult()`. -/
@[py_mirror "logic.common.agent.BaseAgent._stream_round"]
def streamRound (cs : List Chunk) : List String × List Event × Completion :=
  let r := cs.foldl absorbChunk ([], [], none)
  (r.1, r.2.1, r.2.2.getD {})

def contentsOf (cs : List Chunk) : List String :=
  (cs.filter (fun ch => ch.result.isNone && !ch.resent)).filterMap fun ch =>
    if ch.content = "" then none else some ch.content

/-- The events a stream's chunks raise, in order: its reasoning deltas, and a `stream_resent`
where it was sent again. -/
def reasoningEventsOf (cs : List Chunk) : List Event :=
  (cs.filter (·.result.isNone)).filterMap fun ch =>
    if ch.resent then some .streamResent
    else if ch.reasoning = "" then none else some (.reasoningDelta ch.reasoning)

theorem foldl_absorb (cs : List Chunk) (y : List String) (e : List Event) (o : Option Completion) :
    (cs.foldl absorbChunk (y, e, o)).1 = y ++ contentsOf cs ∧
    (cs.foldl absorbChunk (y, e, o)).2.1 = e ++ reasoningEventsOf cs := by
  induction cs generalizing y e o with
  | nil => simp [contentsOf, reasoningEventsOf]
  | cons ch cs ih =>
    simp only [List.foldl_cons]
    cases h : ch.result with
    | some c =>
      have := ih y e (some c)
      simp only [absorbChunk, h] at this ⊢
      simp [contentsOf, reasoningEventsOf, h] at this ⊢
      exact this
    | none =>
      cases hr : ch.resent with
      | true =>
        have hstep : absorbChunk (y, e, o) ch = (y, e ++ [.streamResent], o) := by
          simp [absorbChunk, h, hr]
        rw [hstep]
        obtain ⟨h1, h2⟩ := ih y (e ++ [.streamResent]) o
        refine ⟨?_, ?_⟩
        · rw [h1]; simp [contentsOf, h, hr]
        · rw [h2]; simp [reasoningEventsOf, h, hr]
      | false =>
        have hstep : absorbChunk (y, e, o) ch =
            (y ++ (if ch.content = "" then [] else [ch.content]),
             e ++ (if ch.reasoning = "" then [] else [.reasoningDelta ch.reasoning]), o) := by
          simp [absorbChunk, h, hr]
        rw [hstep]
        obtain ⟨h1, h2⟩ := ih (y ++ (if ch.content = "" then [] else [ch.content]))
          (e ++ (if ch.reasoning = "" then [] else [.reasoningDelta ch.reasoning])) o
        refine ⟨?_, ?_⟩
        · rw [h1]; simp [contentsOf, h, hr]; split <;> simp_all
        · rw [h2]; simp [reasoningEventsOf, h, hr]; split <;> simp_all

/-- DR-016: the loop consumes reasoning deltas and re-emits each as an `agent_reasoning_delta`
event, in order; what the Adapter iterating the stream receives is the content deltas only. -/
@[dr_claim "DR-016.c3"]
theorem reasoning_deltas_are_events (cs : List Chunk) :
    (streamRound cs).2.1 = reasoningEventsOf cs ∧ (streamRound cs).1 = contentsOf cs := by
  have := foldl_absorb cs [] [] none
  simp only [List.nil_append] at this
  exact ⟨this.2, this.1⟩

/-- Before #60: DR-014 said "A provider that ends a stream without a usable terminal state yields an
empty result for that round; the loop treats it as an answered turn with no content rather than
retrying." The empty result is a silent turn: the loop nudges it, sending the request again twice,
and then ends the call `empty_answer`, not `answered`. Kept as the record of the finding. -/
theorem no_terminal_chunk_retried_before :
    (streamRound []).2.2 = {} ∧
    let r := iterate { stream := true } (List.replicate 3 (.ok (streamRound []).2.2)) {}
    r.1 = .result ⟨"", .emptyAnswer⟩ ∧ r.2.requests.length = 3 := by
  decide +kernel

/-- DR-014 (amended, #60): a stream with no usable terminal state yields an empty result for the
round, and that stream is not re-sent: the round makes one request. The loop treats it like any
silent turn: it is nudged (DR-019, twice by default, each nudge one more request), and the call
then ends `empty_answer` (DR-016), not `answered`. -/
@[dr_claim "DR-014.c4"]
theorem empty_stream_is_a_silent_turn :
    (streamRound []).2.2 = {} ∧ (streamRound []).2.2.isEmpty = true ∧
    let r := iterate { stream := true } (List.replicate 3 (.ok (streamRound []).2.2)) {}
    r.1 = .result ⟨"", .emptyAnswer⟩ ∧ nudgeCount r.2 = 2 ∧ r.2.requests.length = 3 := by
  decide +kernel

/-! ### The OpenAI-compatible stream: a drop part-way -/

/-- What the endpoint did with one streaming request: the content deltas it sent, whether the
connection then dropped (a transient failure), and what the repeated non-streaming request
returned if so. -/
structure Wire where
  deltas : List String
  dropped : Bool
  final : Completion
  retried : Completion
  deriving Repr

/-- The content deltas an SSE stream shows before it ends or drops: the non-empty ones. -/
def shownChunks (ds : List String) : List Chunk :=
  (ds.filter (· ≠ "")).map fun d => ({ content := d } : Chunk)

/-- The re-sent answer's text, as one chunk when it has any. -/
def retriedChunks (c : Completion) : List Chunk :=
  if c.content ≠ "" then [{ content := c.content }] else []

/-- The re-sent answer's reasoning, on its own channel, as one chunk when it has any. -/
def reasonChunks (c : Completion) : List Chunk :=
  if c.reasoning ≠ "" then [{ reasoning := c.reasoning }] else []

/-- `OpenAICompatibleChatModel.stream`, the SSE path: on a transient failure part-way it repeats
the request with `complete()` (DR-078). If answer text was already shown, a `resent` chunk comes
first, then the re-sent answer's reasoning and text, then its result (DR-014, amended; #22). The
deltas are the content deltas: a reasoning delta streamed before the drop does not count as text
shown, and is not modelled, nor is the line `_fall_back_to_complete` puts on the reasoning channel
before the re-sent reasoning when reasoning had streamed. Returns the chunks and the number of requests sent. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel.stream"
  "logic.inference.openai_compatible.OpenAICompatibleChatModel._fall_back_to_complete"]
def openaiStream (w : Wire) : List Chunk × Nat :=
  if w.dropped then
    (shownChunks w.deltas ++
      (if (shownChunks w.deltas).isEmpty then [] else [{ resent := true }]) ++
      reasonChunks w.retried ++ retriedChunks w.retried ++ [{ result := some w.retried }], 2)
  else (shownChunks w.deltas ++ [{ result := some w.final }], 1)

/-- The text an Adapter shows as the answer: what streamed after the last `resent` mark (all of
it when there is none). -/
def afterMark (cs : List Chunk) : List String :=
  cs.foldl (fun acc ch => if ch.resent then [] else acc ++ contentsOf [ch]) []

theorem contentsOf_append (a b : List Chunk) :
    contentsOf (a ++ b) = contentsOf a ++ contentsOf b := by
  simp [contentsOf, List.filter_append, List.filterMap_append]

theorem afterMark_fold_plain (xs : List Chunk) (acc : List String)
    (h : ∀ ch ∈ xs, ch.resent = false) :
    xs.foldl (fun acc ch => if ch.resent then [] else acc ++ contentsOf [ch]) acc =
      acc ++ contentsOf xs := by
  induction xs generalizing acc with
  | nil => simp [contentsOf]
  | cons x xs ih =>
    have hx : x.resent = false := h x (by simp)
    rw [List.foldl_cons, ih _ (fun ch hc => h ch (by simp [hc])), ← List.singleton_append,
      contentsOf_append, hx]
    have e0 : contentsOf ([] : List Chunk) = [] := rfl
    simp only [Bool.false_eq_true, ite_false, e0, List.nil_append, List.append_assoc]
    rw [← contentsOf_append, List.singleton_append]

theorem contents_of_map (xs : List String) (h : ∀ x ∈ xs, x ≠ "") :
    contentsOf (xs.map fun d => ({ content := d } : Chunk)) = xs := by
  induction xs with
  | nil => simp [contentsOf]
  | cons x xs ih =>
    have hx : x ≠ "" := h x (by simp)
    rw [List.map_cons, ← List.singleton_append, contentsOf_append,
      ih (fun y hy => h y (by simp [hy]))]
    simp [contentsOf, hx]

theorem contents_of_shown (ds : List String) :
    contentsOf (shownChunks ds) = ds.filter (· ≠ "") :=
  contents_of_map _ (fun x hx => by simpa using (List.mem_filter.mp hx).2)

theorem shown_plain (ds : List String) :
    ∀ ch ∈ shownChunks ds, ch.resent = false ∧ ch.result = none := by
  simp only [shownChunks, List.mem_map]; rintro ch ⟨d, -, rfl⟩; exact ⟨rfl, rfl⟩

theorem shown_isEmpty (ds : List String) :
    (shownChunks ds).isEmpty = (ds.filter (· ≠ "")).isEmpty := by
  unfold shownChunks; generalize ds.filter (· ≠ "") = l; cases l <;> rfl

theorem retried_plain (c : Completion) :
    ∀ ch ∈ retriedChunks c, ch.resent = false ∧ ch.result = none := by
  unfold retriedChunks; split <;> simp

theorem reason_plain (c : Completion) :
    ∀ ch ∈ reasonChunks c, ch.resent = false ∧ ch.result = none := by
  unfold reasonChunks; split <;> simp

theorem reason_no_text (c : Completion) : contentsOf (reasonChunks c) = [] := by
  unfold reasonChunks; split <;> simp [contentsOf]

theorem retried_text (c : Completion) : String.join (contentsOf (retriedChunks c)) = c.content := by
  unfold retriedChunks; split
  · rename_i h; simp [contentsOf, h]
  · rename_i h; simp at h; simp [contentsOf, h]

theorem any_resent_plain (xs : List Chunk) (h : ∀ ch ∈ xs, ch.resent = false) :
    xs.any (·.resent) = false := by
  simpa using h

/-- DR-014.c3 (amended, #22): a streaming round sends at most one more request, and only when its
stream dropped; the stream is marked as resent exactly when it dropped after showing text; and
the text shown after the last mark is the answer the loop acts on. (The hypothesis says the
endpoint's final result carries the text it streamed, as `_StreamAccumulator` assembles it.) -/
@[dr_claim "DR-014.c3" "DR-014.c8" "DR-014.c9"]
theorem resent_once_and_marked (w : Wire)
    (hf : w.final.content = String.join (w.deltas.filter (· ≠ ""))) :
    (openaiStream w).2 ≤ 2 ∧ ((openaiStream w).2 = 2 ↔ w.dropped = true) ∧
    ((openaiStream w).1.any (·.resent) = (w.dropped && !(w.deltas.filter (· ≠ "")).isEmpty)) ∧
    String.join (afterMark (openaiStream w).1) = (streamRound (openaiStream w).1).2.2.content := by
  have hS := shown_plain w.deltas
  have hR0 := retried_plain w.retried
  have hQ := reason_plain w.retried
  have hR : ∀ ch ∈ reasonChunks w.retried ++ retriedChunks w.retried,
      ch.resent = false ∧ ch.result = none := by
    intro ch hc; rcases List.mem_append.mp hc with h | h
    · exact hQ ch h
    · exact hR0 ch h
  have hRT : String.join (contentsOf (reasonChunks w.retried ++ retriedChunks w.retried)) =
      w.retried.content := by
    rw [contentsOf_append, reason_no_text, List.nil_append, retried_text]
  cases hd : w.dropped
  · have e : openaiStream w = (shownChunks w.deltas ++ [{ result := some w.final }], 1) := by
      unfold openaiStream; rw [hd]; rfl
    rw [e]
    refine ⟨by simp, by simp, ?_, ?_⟩
    · rw [List.any_append, any_resent_plain _ (fun ch hc => (hS ch hc).1)]; rfl
    · have h1 : afterMark (shownChunks w.deltas ++ [{ result := some w.final }]) =
          contentsOf (shownChunks w.deltas) := by
        unfold afterMark
        rw [List.foldl_append, afterMark_fold_plain _ _ (fun ch hc => (hS ch hc).1)]
        simp [contentsOf]
      have h2 : (streamRound (shownChunks w.deltas ++ [{ result := some w.final }])).2.2 =
          w.final := by
        simp [streamRound, List.foldl_append, absorbChunk]
      rw [h1, h2, contents_of_shown, hf]
  · by_cases hE : (shownChunks w.deltas).isEmpty = true
    · have hsh : shownChunks w.deltas = [] := List.isEmpty_iff.mp hE
      have e : openaiStream w = ((reasonChunks w.retried ++ retriedChunks w.retried) ++ [{ result := some w.retried }], 2) := by
        unfold openaiStream; rw [hd, if_pos rfl, if_pos hE, hsh]; rfl
      rw [e]
      refine ⟨by simp, by simp, ?_, ?_⟩
      · rw [List.any_append, any_resent_plain _ (fun ch hc => (hR ch hc).1), ← shown_isEmpty, hE]
        rfl
      · have h1 : afterMark ((reasonChunks w.retried ++ retriedChunks w.retried) ++ [{ result := some w.retried }]) =
            contentsOf (reasonChunks w.retried ++ retriedChunks w.retried) := by
          unfold afterMark
          rw [List.foldl_append, afterMark_fold_plain _ _ (fun ch hc => (hR ch hc).1)]
          simp [contentsOf]
        have h2 : (streamRound ((reasonChunks w.retried ++ retriedChunks w.retried) ++ [{ result := some w.retried }])).2.2 =
            w.retried := by
          simp [streamRound, List.foldl_append, absorbChunk]
        rw [h1, h2, hRT]
    · have e : openaiStream w = (shownChunks w.deltas ++ [{ resent := true }] ++
          (reasonChunks w.retried ++ retriedChunks w.retried) ++ [{ result := some w.retried }], 2) := by
        unfold openaiStream; rw [hd, if_pos rfl, if_neg hE]; simp only [List.append_assoc]
      rw [e]
      refine ⟨by simp, by simp, ?_, ?_⟩
      · have : (w.deltas.filter (· ≠ "")).isEmpty = false := by
          rw [← shown_isEmpty]; simpa using hE
        rw [this]; simp
      · have h1 : afterMark (shownChunks w.deltas ++ [{ resent := true }] ++
            (reasonChunks w.retried ++ retriedChunks w.retried) ++ [{ result := some w.retried }]) =
            contentsOf (reasonChunks w.retried ++ retriedChunks w.retried) := by
          unfold afterMark
          simp only [List.foldl_append]
          rw [afterMark_fold_plain _ _ (fun ch hc => (hS ch hc).1)]
          have m1 : ({ resent := true } : Chunk).resent = true := rfl
          have m2 : ({ result := some w.retried } : Chunk).resent = false := rfl
          simp only [List.foldl_cons, List.foldl_nil, m1, m2, ite_true, Bool.false_eq_true, ite_false]
          rw [afterMark_fold_plain _ _ (fun ch hc => (hQ ch hc).1),
            afterMark_fold_plain _ _ (fun ch hc => (hR0 ch hc).1), contentsOf_append]
          simp [contentsOf]
        have h2 : (streamRound (shownChunks w.deltas ++ [{ resent := true }] ++
            (reasonChunks w.retried ++ retriedChunks w.retried) ++ [{ result := some w.retried }])).2.2
            = w.retried := by
          simp [streamRound, List.foldl_append, absorbChunk]
        rw [h1, h2, hRT]

/-- The stream before #22: on a drop it re-sent the request and added nothing, so the person saw
`"Hel"` while the loop acted on `"Goodbye"`. Kept untagged, with its witness below. -/
def openaiStreamBefore (w : Wire) : List Chunk × Nat :=
  let shown := (w.deltas.filter (· ≠ "")).map fun d => ({ content := d } : Chunk)
  if w.dropped then
    let streamed := !shown.isEmpty
    (shown ++ (if w.retried.content ≠ "" && !streamed then [{ content := w.retried.content }] else [])
      ++ [{ result := some w.retried }], 2)
  else (shown ++ [{ result := some w.final }], 1)

/-- DR-014.c3 as first written, refuted before #22: a connection that drops after `"Hel"` was
streamed is answered by a second request; the user has seen `"Hel"` and the loop acts on the
second generation, `"Goodbye"`, with nothing marking the first as cut off. -/
theorem dropped_stream_second_generation_before :
    let w : Wire := ⟨["Hel"], true, {}, { content := "Goodbye" }⟩
    (openaiStreamBefore w).2 = 2 ∧ (streamRound (openaiStreamBefore w).1).1 = ["Hel"] ∧
    (streamRound (openaiStreamBefore w).1).2.2.content = "Goodbye" ∧
    (streamRound (openaiStreamBefore w).1).2.1 = [] := by
  decide +kernel

/-- The same drop now: `"Hel"`, the mark, then `"Goodbye"`, the answer acted on. -/
theorem dropped_stream_now_marked :
    let w : Wire := ⟨["Hel"], true, {}, { content := "Goodbye" }⟩
    (streamRound (openaiStream w).1).1 = ["Hel", "Goodbye"] ∧
    (streamRound (openaiStream w).1).2.1 = [.streamResent] ∧
    afterMark (openaiStream w).1 = ["Goodbye"] ∧
    (streamRound (openaiStream w).1).2.2.content = "Goodbye" := by
  decide +kernel

/-! ### Tool calls: stitched by `index` -/

/-- One `delta.tool_calls` entry. -/
structure CallDelta where
  index : Option Nat := none
  id : String := ""
  name : String := ""
  args : String := ""
  deriving Repr, DecidableEq

structure Slot where
  id : String := ""
  name : String := ""
  args : String := ""
  deriving Repr, DecidableEq

/-- An assembled call: `ToolCall.from_payload` of (id or `call_{i}`, name, raw arguments). -/
structure WireCall where
  id : String
  name : String
  args : String
  deriving Repr, DecidableEq

def slotGet (slots : List (Nat × Slot)) (i : Nat) : Slot := (slots.lookup i).getD {}

def slotSet (slots : List (Nat × Slot)) (i : Nat) (v : Slot) : List (Nat × Slot) :=
  if slots.any (·.1 == i) then slots.map (fun p => if p.1 == i then (i, v) else p)
  else slots ++ [(i, v)]

/-- `_StreamAccumulator._absorb_tool_call`. -/
@[py_mirror "logic.inference.openai_compatible._StreamAccumulator._absorb_tool_call"]
def absorbCall (slots : List (Nat × Slot)) (d : CallDelta) : List (Nat × Slot) :=
  let i := d.index.getD slots.length
  let s := slotGet slots i
  let s := if d.id ≠ "" then { s with id := d.id } else s
  let s := if d.name ≠ "" then { s with name := d.name } else s
  slotSet slots i { s with args := s.args ++ d.args }

def insertByIndex (p : Nat × Slot) : List (Nat × Slot) → List (Nat × Slot)
  | [] => [p]
  | q :: qs => if p.1 ≤ q.1 then p :: q :: qs else q :: insertByIndex p qs

def idOr (id : String) (i : Nat) : String := if id = "" then "call_" ++ toString i else id

/-- `_StreamAccumulator.finish`, the calls: every slot, by index (#23). -/
@[py_mirror "logic.inference.openai_compatible._StreamAccumulator.finish"]
def finishCalls (slots : List (Nat × Slot)) : List WireCall :=
  (slots.foldr insertByIndex []).map fun (i, s) => ⟨idOr s.id i, s.name, s.args⟩

/-- `_StreamAccumulator.finish` before #23: only slots that got a name. -/
def finishCallsBefore (slots : List (Nat × Slot)) : List WireCall :=
  ((slots.foldr insertByIndex []).filter (·.2.name ≠ "")).map
    fun (i, s) => ⟨idOr s.id i, s.name, s.args⟩

/-- `OpenAICompatibleChatModel._normalise`, the calls: every call object, in order. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._normalise"]
def normaliseCalls (calls : List Slot) : List WireCall :=
  (List.range calls.length).zip calls |>.map fun (i, s) => ⟨idOr s.id i, s.name, s.args⟩

def streamCalls (ds : List CallDelta) : List WireCall := finishCalls (ds.foldl absorbCall [])

theorem absorb_fragments (slots : List (Nat × Slot)) (i : Nat) (v : Slot) (fs : List String)
    (h : slots = [(i, v)]) :
    (fs.map fun f => ({ index := some i, args := f } : CallDelta)).foldl absorbCall slots =
      [(i, { v with args := fs.foldl (· ++ ·) v.args })] := by
  induction fs generalizing v slots with
  | nil => simp [h]
  | cons f fs ih =>
    subst h
    simp only [List.map_cons, List.foldl_cons]
    have : absorbCall [(i, v)] { index := some i, args := f } = [(i, { v with args := v.args ++ f })] := by
      simp [absorbCall, slotGet, slotSet]
    rw [this, ih _ _ rfl]

/-- DR-014: tool-call arguments that arrive split across chunks, addressed by `index`, are
stitched back together by the provider implementation (`_StreamAccumulator`), whatever the split. -/
@[dr_claim "DR-014.c2"]
theorem stitched_by_index (id name f0 : String) (fs : List String) (hn : name ≠ "") :
    streamCalls ({ index := some 0, id, name, args := f0 } ::
        fs.map fun f => ({ index := some 0, args := f } : CallDelta)) =
      [⟨idOr id 0, name, fs.foldl (· ++ ·) f0⟩] := by
  have h0 : absorbCall [] { index := some 0, id, name, args := f0 } =
      [(0, { id, name, args := f0 })] := by
    by_cases hi : id = "" <;> simp [absorbCall, slotGet, slotSet, hn, hi]
  simp only [streamCalls, List.foldl_cons, h0]
  rw [absorb_fragments _ 0 _ fs rfl]
  simp [finishCalls, insertByIndex]

/-- Two calls whose deltas interleave are kept apart by their index. -/
theorem interleaved_calls :
    streamCalls [{ index := some 0, id := "a", name := "read_file", args := "{" },
                 { index := some 1, id := "b", name := "list_files", args := "{" },
                 { index := some 0, args := "}" }, { index := some 1, args := "}" }] =
      [⟨"a", "read_file", "{}"⟩, ⟨"b", "list_files", "{}"⟩] := by
  decide +kernel

/-- Before #23: a turn holding one call whose name is empty was one tool call from `complete()`
(the loop runs it and gets an "unknown tool" error back) and no tool call from `stream()` (the
round had no tool call, so it was the turn's answer). Kept as the record of the finding; no longer
tagged. -/
theorem unnamed_call_dropped_by_stream_before :
    normaliseCalls [{ id := "c1", name := "", args := "{}" }] = [⟨"c1", "", "{}"⟩] ∧
    finishCallsBefore ([{ index := some 0, id := "c1", name := "", args := "{}" }].foldl
      absorbCall []) = [] := by
  decide +kernel

/-- The same input as the record above: the stream now has the call too. -/
example : streamCalls [{ index := some 0, id := "c1", name := "", args := "{}" }] =
    [⟨"c1", "", "{}"⟩] := by decide +kernel

/-- The calls of a response, as a server streams them when each arrives in one delta: call `k`
of the list under `index` `k`. -/
def wholeFrom : Nat → List Slot → List CallDelta
  | _, [] => []
  | k, s :: ss => { index := some k, id := s.id, name := s.name, args := s.args } :: wholeFrom (k + 1) ss

/-- The slots those deltas fill: call `k` under key `k`. -/
def indexedFrom : Nat → List Slot → List (Nat × Slot)
  | _, [] => []
  | k, s :: ss => (k, s) :: indexedFrom (k + 1) ss

theorem slot_of_delta (s : Slot) :
    ({ ({ ({ ({} : Slot) with id := if s.id ≠ "" then s.id else ({} : Slot).id } : Slot) with
        name := if s.name ≠ "" then s.name else ({} : Slot).name } : Slot) with
      args := ({} : Slot).args ++ s.args } : Slot) = s := by
  cases s with
  | mk id name args =>
    by_cases hi : id = "" <;> by_cases hn : name = "" <;> simp_all

theorem fold_wholeFrom (ss : List Slot) (k : Nat) (acc : List (Nat × Slot))
    (h : ∀ p ∈ acc, p.1 < k) :
    (wholeFrom k ss).foldl absorbCall acc = acc ++ indexedFrom k ss := by
  induction ss generalizing k acc with
  | nil => simp [wholeFrom, indexedFrom]
  | cons s ss ih =>
    simp only [wholeFrom, indexedFrom, List.foldl_cons]
    have hlook : acc.lookup k = none := by
      rw [List.lookup_eq_none_iff]
      intro p hp; have := h p hp; simp; omega
    have hany : acc.any (·.1 == k) = false := by
      rw [List.any_eq_false]; intro p hp; have := h p hp; simp; omega
    have hstep : absorbCall acc { index := some k, id := s.id, name := s.name, args := s.args } =
        acc ++ [(k, s)] := by
      have := slot_of_delta s
      simp only [absorbCall, slotGet, slotSet, hlook, hany, Option.getD_none, Option.getD_some]
      simp only [Bool.false_eq_true, ite_false]
      congr 2
      by_cases hi : s.id = "" <;> by_cases hn : s.name = "" <;>
        simp_all
    rw [hstep, ih (k + 1) (acc ++ [(k, s)])]
    · simp
    · intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · have := h p hp; omega
      · simp at hp; subst hp; simp

theorem insert_front (p : Nat × Slot) (l : List (Nat × Slot)) (h : ∀ q ∈ l, p.1 ≤ q.1) :
    insertByIndex p l = p :: l := by
  cases l with
  | nil => rfl
  | cons q qs => simp [insertByIndex, h q (by simp)]

theorem sort_indexedFrom (ss : List Slot) (k : Nat) :
    (indexedFrom k ss).foldr insertByIndex [] = indexedFrom k ss := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih =>
    simp only [indexedFrom, List.foldr_cons, ih]
    apply insert_front
    intro q hq
    suffices ∀ (j : Nat) (l : List Slot), q ∈ indexedFrom j l → j ≤ q.1 by
      have := this (k + 1) ss hq; simp; omega
    intro j l hq'
    induction l generalizing j with
    | nil => simp [indexedFrom] at hq'
    | cons t ts ih2 =>
      simp only [indexedFrom, List.mem_cons] at hq'
      rcases hq' with rfl | hq'
      · simp
      · have := ih2 (j + 1) hq'; omega

theorem indexedFrom_zip (ss : List Slot) (k : Nat) :
    indexedFrom k ss = (List.range' k ss.length).zip ss := by
  induction ss generalizing k with
  | nil => simp [indexedFrom]
  | cons s ss ih => simp [indexedFrom, List.range'_succ, ih]

/-- DR-014: the final chunk carries a result "equivalent to what `complete()` would have returned
for the same request — content, tool calls, usage, and finish reason". For the tool calls: a
response whose calls are streamed one per delta, under `index` `0, 1, …`, ends with exactly the
calls `_normalise` builds from the same calls, a call with no name included (#23). Content,
usage and finish reason are not modelled here; arguments split across deltas are
`stitched_by_index`. -/
@[dr_claim "DR-014.c1"]
theorem stream_calls_equal_complete (calls : List Slot) :
    streamCalls (wholeFrom 0 calls) = normaliseCalls calls := by
  simp only [streamCalls, finishCalls, normaliseCalls]
  rw [fold_wholeFrom calls 0 [] (by simp), List.nil_append, sort_indexedFrom,
    indexedFrom_zip, List.range_eq_range']

/-! ### The reasoning channel -/

/-- `_REASONING_FIELDS`. -/
def reasoningFields : List String := ["reasoning", "reasoning_content", "thinking"]

/-- `payload.get(field)` when it is a non-empty string. -/
def pick (p : List (String × String)) (k : String) : Option String :=
  match p.lookup k with
  | some v => if v = "" then none else some v
  | none => none

theorem pick_ne (p : List (String × String)) (k v : String) (h : pick p k = some v) : v ≠ "" := by
  unfold pick at h; split at h
  · split at h
    · simp at h
    · simp at h; subst h; assumption
  · simp at h

/-- `_reasoning_of`, over the string-valued keys of a payload (a non-string value is skipped by
the `isinstance` check, so it is simply absent here). -/
@[py_mirror "logic.inference.openai_compatible._reasoning_of"]
def reasoningOf (p : List (String × String)) : String :=
  match pick p "reasoning", pick p "reasoning_content", pick p "thinking" with
  | some v, _, _ => v
  | none, some v, _ => v
  | none, none, some v => v
  | none, none, none => ""

/-- DR-016: the provider reads whichever of the known fields the runtime used: the result is
empty only when every known field is absent or empty, and otherwise it is one field's text. -/
@[dr_claim "DR-016.c1"]
theorem reasoning_read_from_any_field (p : List (String × String)) :
    (reasoningOf p = "" ↔ ∀ k ∈ reasoningFields, pick p k = none) ∧
    (reasoningOf p ≠ "" → ∃ k ∈ reasoningFields, pick p k = some (reasoningOf p)) := by
  have n1 := pick_ne p "reasoning"
  have n2 := pick_ne p "reasoning_content"
  have n3 := pick_ne p "thinking"
  unfold reasoningOf
  cases h1 : pick p "reasoning" <;> cases h2 : pick p "reasoning_content" <;>
    cases h3 : pick p "thinking" <;> simp_all [reasoningFields]

/-- The assistant message `CompletionResult.to_message()` appends to the history. -/
structure Message where
  content : Option String
  calls : List String
  deriving Repr, DecidableEq

@[py_mirror "logic.inference.types.CompletionResult.to_message"]
def toMessage (c : Completion) : Message :=
  ⟨if c.content = "" then none else some c.content, c.calls.map (·.name)⟩

/-- DR-016: the message replayed to the model does not depend on, and so never carries, the
reasoning. -/
@[dr_claim "DR-016.c2"]
theorem to_message_omits_reasoning (c : Completion) (r : String) :
    toMessage { c with reasoning := r } = toMessage c := rfl

/-- `_ControlTokenFilter._MAX_HELD`. -/
def maxHeld : Nat := 64

/-- Index of the first `<|`. -/
def findOpen : List Char → Option Nat
  | [] => none
  | a :: rest => if a = '<' ∧ rest.head? = some '|' then some 0 else (findOpen rest).map (· + 1)

/-- Index of the last `<|` at or after position `i`, else `best` (`str.rfind`). -/
def lastOpenFrom : List Char → Nat → Nat → Nat
  | [], _, best => best
  | a :: rest, i, best =>
    lastOpenFrom rest (i + 1) (if a = '<' ∧ rest.head? = some '|' then i else best)

/-- `remainder.rfind("<|")`, for a fragment that starts with `<|` (so never `-1`). -/
def lastOpen (l : List Char) : Nat := lastOpenFrom l 0 0

/-- `_ControlTokenFilter._release`: an over-long fragment with no `>` is let out up to its last
`<|`, which is held when that tail fits; otherwise whole, but for a trailing `<` (#24). -/
@[py_mirror "logic.inference.openai_compatible._ControlTokenFilter._release"]
def release (out rem : List Char) : List Char × List Char :=
  let last := lastOpen rem
  if 0 < last ∧ rem.length - last ≤ maxHeld then (out ++ rem.take last, rem.drop last)
  else if rem.getLast? = some '<' then (out ++ rem.dropLast, ['<'])
  else (out ++ rem, [])

/-- The `while buffer:` loop of `_ControlTokenFilter.feed`: (emitted, held). -/
def feedLoop : Nat → List Char → List Char → List Char × List Char
  | 0, buf, out => (out ++ buf, [])
  | _ + 1, [], out => (out, [])
  | n + 1, b :: bs, out =>
    match findOpen (b :: bs) with
    | none =>
      if (b :: bs).getLast? = some '<' then (out ++ (b :: bs).dropLast, ['<'])
      else (out ++ (b :: bs), [])
    | some st =>
      let out := out ++ (b :: bs).take st
      let rem := (b :: bs).drop st
      match rem.findIdx? (· = '>') with
      | none => if rem.length > maxHeld then release out rem else (out, rem)
      | some e =>
        -- Longer than any marker: the `<|` is literal text (#24).
        if maxHeld ≤ e then feedLoop n (rem.drop 2) (out ++ rem.take 2)
        else feedLoop n (rem.drop (e + 1)) out

/-- The same loop before #24: an over-long fragment was released whole. -/
def feedLoopBefore : Nat → List Char → List Char → List Char × List Char
  | 0, buf, out => (out ++ buf, [])
  | _ + 1, [], out => (out, [])
  | n + 1, b :: bs, out =>
    match findOpen (b :: bs) with
    | none =>
      if (b :: bs).getLast? = some '<' then (out ++ (b :: bs).dropLast, ['<'])
      else (out ++ (b :: bs), [])
    | some st =>
      let out := out ++ (b :: bs).take st
      let rem := (b :: bs).drop st
      match rem.findIdx? (· = '>') with
      | none => if rem.length > maxHeld then (out ++ rem, []) else (out, rem)
      | some e => feedLoopBefore n (rem.drop (e + 1)) out

/-- `_ControlTokenFilter.feed`: (emitted text, new held fragment). -/
@[py_mirror "logic.inference.openai_compatible._ControlTokenFilter.feed"
  "logic.inference.openai_compatible._ControlTokenFilter.flush"]
def feed (held text : List Char) : List Char × List Char :=
  feedLoop (held.length + text.length + 1) (held ++ text) []

/-- A whole reasoning stream through one filter: every delta fed, then `flush()`. -/
def filterStream (ds : List String) : String :=
  let r := ds.foldl (fun (acc : List Char × List Char) d =>
    let o := feed acc.2 d.toList
    (acc.1 ++ o.1, o.2)) ([], [])
  String.ofList (r.1 ++ r.2)

/-- `_NativeAccumulator`'s reasoning: the `thinking` deltas through the same filter (#24). -/
@[py_mirror "logic.inference.ollama_chat._NativeAccumulator.absorb"
  "logic.inference.ollama_chat._NativeAccumulator.finish"]
def nativeReasoning (ds : List String) : String := filterStream ds

/-- A whole stream through the filter before #24. -/
def filterStreamBefore (ds : List String) : String :=
  let r := ds.foldl (fun (acc : List Char × List Char) d =>
    let o := feedLoopBefore (acc.2.length + d.length + 1) (acc.2 ++ d.toList) []
    (acc.1 ++ o.1, o.2)) ([], [])
  String.ofList (r.1 ++ r.2)

/-- Before #24, two ways a marker got through: the Ollama native client (`/api/chat`, DR-035)
had no filter, so `<|channel>` reached the reasoning channel as is; and a held fragment longer
than 64 characters was released whole, including a `<|` at its end that opened a marker the next
delta closed, so `<|end|>` got through. Kept as the record of the finding; no longer tagged. -/
theorem marker_not_caught_before :
    String.join ["<|channel>hi"] = "<|channel>hi" ∧
    filterStreamBefore ["<|" ++ String.ofList (List.replicate 70 'a') ++ "<|", "end|>"] =
      "<|" ++ String.ofList (List.replicate 70 'a') ++ "<|end|>" := by
  decide +kernel

/-- The same inputs, now caught. -/
example :
    nativeReasoning ["<|channel>hi"] = "hi" ∧
    filterStream ["<|" ++ String.ofList (List.replicate 70 'a') ++ "<|", "end|>"] =
      "<|" ++ String.ofList (List.replicate 70 'a') := by
  decide +kernel

theorem release_held_le (out rem : List Char) : (release out rem).2.length ≤ maxHeld := by
  dsimp only [release]
  by_cases h1 : 0 < lastOpen rem ∧ rem.length - lastOpen rem ≤ maxHeld
  · rw [if_pos h1, List.length_drop]; exact h1.2
  · rw [if_neg h1]
    by_cases h2 : rem.getLast? = some '<'
    · rw [if_pos h2]; simp [maxHeld]
    · rw [if_neg h2]; simp

theorem release_keeps (out rem : List Char) :
    (release out rem).1 ++ (release out rem).2 = out ++ rem := by
  dsimp only [release]
  by_cases h1 : 0 < lastOpen rem ∧ rem.length - lastOpen rem ≤ maxHeld
  · rw [if_pos h1]; simp [List.append_assoc, List.take_append_drop]
  · rw [if_neg h1]
    by_cases h2 : rem.getLast? = some '<'
    · rw [if_pos h2]
      obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp h2
      rw [hy]; simp
    · rw [if_neg h2]; simp

theorem feedLoop_held_le (n : Nat) (buf out : List Char) :
    (feedLoop n buf out).2.length ≤ maxHeld := by
  induction n generalizing buf out with
  | zero => simp [feedLoop]
  | succ n ih =>
    cases buf with
    | nil => simp [feedLoop]
    | cons b bs =>
      simp only [feedLoop]
      split
      · split <;> simp [maxHeld]
      · split
        · split
          · exact release_held_le _ _
          · simp only; omega
        · split
          · exact ih _ _
          · exact ih _ _

theorem feedLoop_keeps (n : Nat) (buf out : List Char) (hn : 0 < n) (h : '>' ∉ buf) :
    (feedLoop n buf out).1 ++ (feedLoop n buf out).2 = out ++ buf := by
  cases n with
  | zero => omega
  | succ n =>
    cases buf with
    | nil => simp [feedLoop]
    | cons b bs =>
      simp only [feedLoop]
      split
      · split
        · rename_i hl
          obtain ⟨ys, hy⟩ := List.getLast?_eq_some_iff.mp hl
          rw [hy]; simp
        · simp
      · rename_i st _
        have hr : ((b :: bs).drop st).findIdx? (· = '>') = none := by
          rw [List.findIdx?_eq_none_iff]
          intro x hx
          simp only [decide_eq_false_iff_not]
          intro hx'; subst hx'; exact h (List.mem_of_mem_drop hx)
        simp only [hr]
        split
        · rw [release_keeps]; simp [List.append_assoc, List.take_append_drop]
        · simp [List.append_assoc, List.take_append_drop]

/-- DR-016: a held-back fragment never exceeds 64 characters (a longer one is released), and text
with no closing `>` comes out whole once `flush()` returns what is held: nothing is swallowed. -/
@[dr_claim "DR-016.c6"]
theorem held_fragment_bounded (held text : List Char) :
    (feed held text).2.length ≤ maxHeld ∧
    ('>' ∉ held ++ text → (feed held text).1 ++ (feed held text).2 = held ++ text) := by
  refine ⟨feedLoop_held_le _ _ _, fun h => ?_⟩
  simpa [feed] using feedLoop_keeps _ (held ++ text) [] (by omega) h

/-- A template marker: `<|`, a body with no `>`, then `>`. -/
def marker (m : List Char) : List Char := '<' :: '|' :: (m ++ ['>'])

theorem findIdx_close' (m rest : List Char) (hm : '>' ∉ m) :
    (m ++ '>' :: rest).findIdx? (· = '>') = some m.length := by
  induction m with
  | nil => simp [List.findIdx?_cons]
  | cons c cs ih =>
    have hc : c ≠ '>' := fun e => hm (e ▸ List.mem_cons_self ..)
    have hcs : '>' ∉ cs := fun h => hm (List.mem_cons_of_mem _ h)
    simp [List.findIdx?_cons, hc, ih hcs]

theorem findIdx_close (m : List Char) (hm : '>' ∉ m) :
    (m ++ ['>']).findIdx? (· = '>') = some m.length := findIdx_close' m [] hm

/-- A whole marker, from an empty output, leaves nothing out and nothing held. -/
theorem feedLoop_marker (m : List Char) (hm : '>' ∉ m) (hlen : m.length + 3 ≤ maxHeld)
    (n : Nat) (hn : 2 ≤ n) (out : List Char) : feedLoop n (marker m) out = (out, []) := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hf : findOpen (marker m) = some 0 := by simp [marker, findOpen]
  have hi : ('<' :: '|' :: (m ++ ['>'])).findIdx? (· = '>') = some (m.length + 2) := by
    simp [List.findIdx?_cons, findIdx_close m hm]
  simp only [marker] at hf ⊢
  simp only [feedLoop, hf, List.take_zero, List.append_nil, List.drop_zero, hi]
  rw [if_neg (by omega)]
  simp [List.drop_eq_nil_of_le, feedLoop]

/-- DR-016: "Template markers are stripped from the reasoning channel by a filter that holds text
back from an opening `<|` until its closing `>` arrives, so a marker split across deltas is still
caught." A marker whose body has no `>`, at most 64 characters long in all, split at any point
into two deltas fed one after the other, comes out as nothing: neither delta emits any of it,
and nothing is left held for `flush()`. Since #24 the Ollama native client's `thinking` goes
through the same filter (`nativeReasoning`). Not covered: text before the marker in the same
delta, and splits into three or more deltas. -/
@[dr_claim "DR-016.c5"]
theorem split_marker_caught (m : List Char) (hm : '>' ∉ m) (hlen : m.length + 3 ≤ maxHeld)
    (k : Nat) :
    let o1 := feed [] ((marker m).take k)
    let o2 := feed o1.2 ((marker m).drop k)
    o1.1 ++ o2.1 ++ o2.2 = [] := by
  have whole : feed [] (marker m) = ([], []) := by
    unfold feed; apply feedLoop_marker m hm hlen; simp [marker]
  rcases Nat.lt_or_ge k 1 with h0 | h1
  · -- k = 0: nothing in the first delta.
    obtain rfl : k = 0 := by omega
    have empty : feed [] [] = ([], []) := by simp [feed, feedLoop]
    simp only [List.take_zero, List.drop_zero, empty, List.nil_append, whole]
  rcases Nat.lt_or_ge k 2 with h1' | h2
  · -- k = 1: the first delta is `<`, held as a possible start.
    obtain rfl : k = 1 := by omega
    have o1 : feed [] ((marker m).take 1) = ([], ['<']) := by
      simp [marker, feed, feedLoop, findOpen]
    have back : ['<'] ++ (marker m).drop 1 = marker m := by simp [marker]
    simp only [o1]
    unfold feed; rw [back, feedLoop_marker m hm hlen _ (by simp [marker])]; simp
  rcases Nat.lt_or_ge k (m.length + 3) with hk | hk
  · -- the first delta is `<|` and part of the body: held whole.
    have htake : (marker m).take k = '<' :: '|' :: m.take (k - 2) := by
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
      simp [marker, List.take_append_of_le_length (show j ≤ m.length by omega)]
    have hno : ('<' :: '|' :: m.take (k - 2)).findIdx? (· = '>') = none := by
      rw [List.findIdx?_eq_none_iff]
      intro x hx
      simp only [decide_eq_false_iff_not]
      intro e; subst e
      simp only [List.mem_cons] at hx
      rcases hx with h | h | h
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact hm (List.mem_of_mem_take h)
    have hl : ('<' :: '|' :: m.take (k - 2)).length ≤ maxHeld := by
      simp [List.length_take]; omega
    have o1 : feed [] ((marker m).take k) = ([], '<' :: '|' :: m.take (k - 2)) := by
      rw [htake]
      unfold feed
      simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_cons]
      simp only [feedLoop, findOpen, List.head?_cons, and_self, ite_true, List.take_zero,
        List.append_nil, List.drop_zero, hno]
      rw [if_neg (by omega)]
    have back : ('<' :: '|' :: m.take (k - 2)) ++ (marker m).drop k = marker m := by
      rw [← htake, List.take_append_drop]
    simp only [o1]
    unfold feed; rw [back, feedLoop_marker m hm hlen _ (by simp [marker]; omega)]; simp
  · -- the first delta holds the whole marker.
    have ht : (marker m).take k = marker m := List.take_of_length_le (by simp [marker]; omega)
    have hd : (marker m).drop k = [] := List.drop_eq_nil_of_le (by simp [marker]; omega)
    simp only [ht, hd, whole]
    simp [feed, feedLoop]

/-- `_strip_markers`: one whole reasoning field through the filter, then `flush()`. -/
@[py_mirror "logic.inference.openai_compatible._strip_markers"]
def stripMarkers (text : String) : String := filterStream [text]

/-- DR-016 (amended for #24): "Every reasoning text goes through the filter": Ollama's native
`thinking` is the same `filterStream` as the OpenAI-compatible deltas, and `_strip_markers`
is one delta of it (both checked against the Python by differential tests). That
`OpenAICompatibleChatModel._normalise` passes its reasoning through `_strip_markers` is not
modelled: `normaliseCalls` covers only its calls; a unit test covers it. -/
@[dr_claim "DR-016.c9"]
theorem every_reasoning_filtered (ds : List String) (t : String) :
    nativeReasoning ds = filterStream ds ∧ stripMarkers t = filterStream [t] :=
  ⟨rfl, rfl⟩

example : stripMarkers "<|channel>plan" = "plan" := by decide +kernel

/-- DR-016 (amended for #24): "An over-long fragment is released only up to its last `<|`, which
stays held when what follows it fits the bound, so a marker that opens at the end of a long
fragment and closes in the next delta is still caught." For any fragment with a later `<|` whose
tail fits: what comes before it is let out and the tail is held. The second part is the
finding's input, now caught. -/
@[dr_claim "DR-016.c10"]
theorem release_holds_last_open (out rem : List Char) (h0 : 0 < lastOpen rem)
    (hfit : rem.length - lastOpen rem ≤ maxHeld) :
    release out rem = (out ++ rem.take (lastOpen rem), rem.drop (lastOpen rem)) ∧
    filterStream ["<|" ++ String.ofList (List.replicate 70 'a') ++ "<|", "end|>"] =
      "<|" ++ String.ofList (List.replicate 70 'a') := by
  refine ⟨?_, by decide +kernel⟩
  dsimp only [release]
  rw [if_pos ⟨h0, hfit⟩]

theorem release_prefix (out rem : List Char) : out <+: (release out rem).1 := by
  dsimp only [release]
  split
  · exact List.prefix_append _ _
  · split <;> exact List.prefix_append _ _

/-- Whatever was emitted before stays at the front of what the loop emits. -/
theorem feedLoop_prefix (n : Nat) (buf out : List Char) : out <+: (feedLoop n buf out).1 := by
  induction n generalizing buf out with
  | zero => exact List.prefix_append _ _
  | succ n ih =>
    cases buf with
    | nil => exact List.prefix_refl _
    | cons b bs =>
      simp only [feedLoop]
      split
      · split <;> exact List.prefix_append _ _
      · split
        · split
          · exact (List.prefix_append _ _).trans (release_prefix _ _)
          · exact List.prefix_append _ _
        · split
          · refine List.IsPrefix.trans ?_ (ih _ _)
            rw [List.append_assoc]; exact List.prefix_append _ _
          · exact (List.prefix_append _ _).trans (ih _ _)

/-- DR-016 (amended for #24): "A `<|` whose `>` comes 64 or more characters later is literal
text, so prose between it and a far `>` is not swallowed." Text that opens with `<|` and first
closes with `>` 64 or more characters on keeps its `<|` at the front of what is emitted: it is
not a marker. (What comes after it is scanned again, and a later `<|` that closes within 64
characters is still a marker.) -/
@[dr_claim "DR-016.c11"]
theorem far_close_is_literal (m rest : List Char) (hm : '>' ∉ m) (hfar : maxHeld ≤ m.length + 2) :
    ['<', '|'] <+: (feed [] ('<' :: '|' :: (m ++ '>' :: rest))).1 := by
  have hi : ('<' :: '|' :: (m ++ '>' :: rest)).findIdx? (· = '>') = some (m.length + 2) := by
    simp [List.findIdx?_cons, findIdx_close' m rest hm]
  unfold feed
  simp only [List.nil_append, List.length_nil, Nat.zero_add, List.length_cons, List.length_append]
  simp only [feedLoop, findOpen, List.head?_cons, and_self, ite_true, List.take_zero,
    List.append_nil, List.drop_zero, hi]
  rw [if_pos hfar]
  exact feedLoop_prefix _ _ _

/-- The reviewer's input: prose with a literal `<|` and a `>` 120 characters later comes out
whole from one reply. -/
example : filterStream ["Use x <|y to mean " ++ String.ofList (List.replicate 100 'z') ++
    ". If a > b then done."] =
    "Use x <|y to mean " ++ String.ofList (List.replicate 100 'z') ++ ". If a > b then done." := by
  decide +kernel

/-- `_StreamAccumulator`'s two text channels. -/
structure Acc where
  content : List String := []
  reasoning : List Char := []
  held : List Char := []
  deriving Repr, DecidableEq

/-- `_StreamAccumulator.absorb`, the text channels: returns the `(content, reasoning)` deltas. -/
@[py_mirror "logic.inference.openai_compatible._StreamAccumulator.absorb"]
def absorbText (a : Acc) (content reasoning : String) : (String × String) × Acc :=
  let o := feed a.held reasoning.toList
  ((content, String.ofList o.1),
   { content := a.content ++ (if content = "" then [] else [content]),
     reasoning := a.reasoning ++ o.1, held := o.2 })

def absorbAll (a : Acc) : List (String × String) → Acc
  | [] => a
  | (c, r) :: ds => absorbAll (absorbText a c r).2 ds

/-- `"".join(...)`. -/
def cat (l : List String) : String := l.foldr (· ++ ·) ""

theorem cat_append (a b : List String) : cat (a ++ b) = cat a ++ cat b := by
  induction a with
  | nil => simp [cat]
  | cons x xs ih => simp only [cat, List.cons_append, List.foldr_cons] at ih ⊢; rw [ih, String.append_assoc]

theorem absorbAll_content (a : Acc) (ds : List (String × String)) :
    cat (absorbAll a ds).content = cat a.content ++ cat (ds.map Prod.fst) := by
  induction ds generalizing a with
  | nil => simp [absorbAll, cat]
  | cons d ds ih =>
    obtain ⟨c, r⟩ := d
    simp only [absorbAll, ih, absorbText, List.map_cons, cat_append]
    by_cases hc : c = "" <;> simp [hc, cat, String.append_assoc]

/-- DR-016: only the reasoning channel is filtered. Every content delta is yielded exactly as it
arrived, and the assembled content is the deltas joined; a marker in the answer is kept while the
same marker in the reasoning is stripped. -/
@[dr_claim "DR-016.c7"]
theorem answer_channel_untouched (a : Acc) (c r : String) (ds : List (String × String)) :
    (absorbText a c r).1.1 = c ∧
    cat (absorbAll {} ds).content = cat (ds.map Prod.fst) ∧
    (absorbText {} "<|end|>" "<|end|>").1 = ("<|end|>", "") := by
  refine ⟨rfl, by simpa [cat] using absorbAll_content {} ds, by decide +kernel⟩

/-! ### `reasoning_effort` in the request body (DR-020) -/

/-- The `reasoning_effort` value `_request_body` sends: `request_extras` first, then the
parameter "when set" (truthy). -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._request_body"]
def effortField (extras : List (String × String)) (effort : Option String) : Option String :=
  match effort with
  | some e => if e ≠ "" then some e else extras.lookup "reasoning_effort"
  | none => extras.lookup "reasoning_effort"

/-- DR-020: sent as the standard `reasoning_effort` field when set, and omitted otherwise (unless
the operator's own `request_extras` names the field: that is configuration, passed through). -/
@[dr_claim "DR-020.c1"]
theorem effort_sent_iff_set (extras : List (String × String)) (effort : Option String)
    (h : extras.lookup "reasoning_effort" = none) :
    effortField extras effort = (effort.filter (· ≠ "")) := by
  cases effort with
  | none => simp [effortField, h]
  | some e => by_cases he : e = "" <;> simp [effortField, h, he, Option.filter]

end AutoSE.AgentLoop
