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

/-- `StreamChunk`. -/
structure Chunk where
  content : String := ""
  reasoning : String := ""
  result : Option Completion := none
  deriving Repr, DecidableEq

/-- One chunk folded into (yielded text, emitted events, the terminal result so far). -/
def absorbChunk (acc : List String × List Event × Option Completion) (ch : Chunk) :
    List String × List Event × Option Completion :=
  match ch.result with
  | some c => (acc.1, acc.2.1, some c)
  | none =>
    (acc.1 ++ (if ch.content = "" then [] else [ch.content]),
     acc.2.1 ++ (if ch.reasoning = "" then [] else [.reasoningDelta ch.reasoning]),
     acc.2.2)

/-- `BaseAgent._stream_round` (cancellation aside): content deltas are yielded, reasoning deltas
are emitted as `agent_reasoning_delta`, and a stream with no terminal chunk yields
`CompletionResult()`. -/
@[py_mirror "logic.common.agent.BaseAgent._stream_round"]
def streamRound (cs : List Chunk) : List String × List Event × Completion :=
  let r := cs.foldl absorbChunk ([], [], none)
  (r.1, r.2.1, r.2.2.getD {})

def contentsOf (cs : List Chunk) : List String :=
  (cs.filter (·.result.isNone)).filterMap fun ch => if ch.content = "" then none else some ch.content

def reasoningEventsOf (cs : List Chunk) : List Event :=
  (cs.filter (·.result.isNone)).filterMap fun ch =>
    if ch.reasoning = "" then none else some (.reasoningDelta ch.reasoning)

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
      have := ih (y ++ (if ch.content = "" then [] else [ch.content]))
        (e ++ (if ch.reasoning = "" then [] else [.reasoningDelta ch.reasoning])) o
      simp only [absorbChunk, h] at this ⊢
      refine ⟨?_, ?_⟩
      · rw [this.1]; simp [contentsOf, h]; split <;> simp_all
      · rw [this.2]; simp [reasoningEventsOf, h]; split <;> simp_all

/-- DR-016: the loop consumes reasoning deltas and re-emits each as an `agent_reasoning_delta`
event, in order; what the Adapter iterating the stream receives is the content deltas only. -/
@[dr_claim "DR-016.c3"]
theorem reasoning_deltas_are_events (cs : List Chunk) :
    (streamRound cs).2.1 = reasoningEventsOf cs ∧ (streamRound cs).1 = contentsOf cs := by
  have := foldl_absorb cs [] [] none
  simp only [List.nil_append] at this
  exact ⟨this.2, this.1⟩

/-- DR-014: "A provider that ends a stream without a usable terminal state yields an empty result
for that round; the loop treats it as an answered turn with no content rather than retrying."
The empty result is a silent turn: the loop nudges it, sending the request again twice, and then
ends the call `empty_answer`, not `answered`. -/
@[dr_refutes "DR-014.c4" 60]
theorem no_terminal_chunk_retried :
    (streamRound []).2.2 = {} ∧
    let r := iterate { stream := true } (List.replicate 3 (.ok (streamRound []).2.2)) {}
    r.1 = .result ⟨"", .emptyAnswer⟩ ∧ r.2.requests.length = 3 := by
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

/-- `OpenAICompatibleChatModel.stream`, the SSE path: on a transient failure part-way it repeats
the request with `complete()`; "Anything already shown stays shown; the final result below is
authoritative". Returns the chunks and the number of requests sent. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel.stream"]
def openaiStream (w : Wire) : List Chunk × Nat :=
  let shown := (w.deltas.filter (· ≠ "")).map fun d => ({ content := d } : Chunk)
  if w.dropped then
    let streamed := !shown.isEmpty
    (shown ++ (if w.retried.content ≠ "" && !streamed then [{ content := w.retried.content }] else [])
      ++ [{ result := some w.retried }], 2)
  else (shown ++ [{ result := some w.final }], 1)

/-- DR-014: "A streaming round never issues a second request to recover its tool calls, and the
text the user sees is the text of the turn the loop acted on." A connection that drops after
`"Hel"` was streamed is answered by a second request; the user has seen `"Hel"` and the loop acts
on the second generation, `"Goodbye"`. -/
@[dr_refutes "DR-014.c3" 22]
theorem dropped_stream_second_generation :
    let w : Wire := ⟨["Hel"], true, {}, { content := "Goodbye" }⟩
    (openaiStream w).2 = 2 ∧ (streamRound (openaiStream w).1).1 = ["Hel"] ∧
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

/-- `_StreamAccumulator.finish`, the calls: by index, and only slots that got a name. -/
@[py_mirror "logic.inference.openai_compatible._StreamAccumulator.finish"]
def finishCalls (slots : List (Nat × Slot)) : List WireCall :=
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
  simp [finishCalls, insertByIndex, hn]

/-- Two calls whose deltas interleave are kept apart by their index. -/
theorem interleaved_calls :
    streamCalls [{ index := some 0, id := "a", name := "read_file", args := "{" },
                 { index := some 1, id := "b", name := "list_files", args := "{" },
                 { index := some 0, args := "}" }, { index := some 1, args := "}" }] =
      [⟨"a", "read_file", "{}"⟩, ⟨"b", "list_files", "{}"⟩] := by
  decide +kernel

/-- DR-014: the final chunk carries a result "equivalent to what `complete()` would have returned
for the same request — content, tool calls, usage, and finish reason". A turn holding one call
whose name is empty is one tool call from `complete()` (the loop runs it and gets an "unknown
tool" error back) and no tool call from `stream()` (the round has no tool call, so it is the
turn's answer). -/
@[dr_refutes "DR-014.c1" 23]
theorem unnamed_call_dropped_by_stream :
    normaliseCalls [{ id := "c1", name := "", args := "{}" }] = [⟨"c1", "", "{}"⟩] ∧
    streamCalls [{ index := some 0, id := "c1", name := "", args := "{}" }] = [] := by
  decide +kernel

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
      | none => if rem.length > maxHeld then (out ++ rem, []) else (out, rem)
      | some e => feedLoop n (rem.drop (e + 1)) out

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

/-- `_NativeAccumulator`'s reasoning: the `thinking` deltas, joined, with no filter at all. -/
@[py_mirror "logic.inference.ollama_chat._NativeAccumulator.absorb"
  "logic.inference.ollama_chat._NativeAccumulator.finish"]
def nativeReasoning (ds : List String) : String := String.join ds

/-- DR-016: "Template markers are stripped from the reasoning channel by a filter that holds text
back from an opening `<|` until its closing `>` arrives, so a marker split across deltas is still
caught." Two ways it is not:
* the Ollama native client (`/api/chat`, DR-035) has no filter: `<|channel>` reaches the
  reasoning channel as is;
* in the OpenAI-compatible client, a held fragment longer than 64 characters is released whole,
  including a `<|` at its end that opens a marker the next delta closes: `<|end|>` gets through. -/
@[dr_refutes "DR-016.c5" 24]
theorem marker_not_caught :
    nativeReasoning ["<|channel>hi"] = "<|channel>hi" ∧
    filterStream ["<|" ++ String.ofList (List.replicate 70 'a') ++ "<|", "end|>"] =
      "<|" ++ String.ofList (List.replicate 70 'a') ++ "<|end|>" := by
  decide +kernel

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
          · simp
          · simp only; omega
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
        · simp [List.append_assoc, List.take_append_drop]
        · simp [List.append_assoc, List.take_append_drop]

/-- DR-016: a held-back fragment never exceeds 64 characters (a longer one is released), and text
with no closing `>` comes out whole once `flush()` returns what is held: nothing is swallowed. -/
@[dr_claim "DR-016.c6"]
theorem held_fragment_bounded (held text : List Char) :
    (feed held text).2.length ≤ maxHeld ∧
    ('>' ∉ held ++ text → (feed held text).1 ++ (feed held text).2 = held ++ text) := by
  refine ⟨feedLoop_held_le _ _ _, fun h => ?_⟩
  simpa [feed] using feedLoop_keeps _ (held ++ text) [] (by omega) h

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
