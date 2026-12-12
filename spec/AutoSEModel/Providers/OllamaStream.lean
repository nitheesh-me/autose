/-
Ollama's native stream and how it fails (DR-079, amended for #13 and #43):
`OllamaChatModel.stream` (`src/logic/inference/ollama_chat.py`), beside the OpenAI-compatible
`stream` of `Providers.Network`, whose exception model (`Failure`, `Attempt`, `Err`) it reuses.

Two things differ from the OpenAI-compatible client, and the model follows the code in both:

* Its HTTP errors are read by its own `_raise_for_http_error` (`Retry.classifyOllama`): a
  tool-call parse error at any status is a `MalformedToolCallError` (DR-039). That override is also
  what the inherited `_post_once` calls, so the retried non-streaming request (`complete` →
  `_post`) classifies a non-transient status Ollama's way: `opost`.
* On a non-transient status the stream does not fall back: after `_raise_for_http_error` it
  raises `InferenceError("inference backend returned HTTP <code>")`, where the OpenAI-compatible
  stream falls back to the retried request (`differs_on_non_transient_status`).

An NDJSON stream can also carry an error line (`{"error": ...}`), which `_NativeAccumulator.absorb`
reads with `Retry.classifyInStream`. One holding "rate limit" raises `_RateLimitedInStream`, which
`stream` catches and answers with the retried request (#43); any other is AutoSE's own error and
leaves `stream` as it is. Lines that do not parse are skipped. A reply from the retried request is
taken to be a reply (`ok`), not an error line. `inference.stream: false` (the plain request, #109)
is not this path.
-/
import AutoSEModel.Trace
import AutoSEModel.Retry
import AutoSEModel.Providers.Network

namespace AutoSE.Providers.OllamaStream
open AutoSE.Retry (classifyOllama classifyInStream Classified contains)
open AutoSE.Providers.Network

/-! ## How an Ollama call ends -/

/-- The network model's endings, plus the one only Ollama's client raises. -/
inductive OErr
  | net (e : Err)
  | malformedToolCall   -- `MalformedToolCallError` (DR-039)
  deriving DecidableEq, Repr, Inhabited

inductive OOnce
  | ok
  | transient (final : OErr)
  | fail (e : OErr)
  deriving DecidableEq, Repr, Inhabited

/-- Ollama's `_raise_for_http_error` on a non-transient status, then the generic
`InferenceError` that follows it in `_post_once` and in `stream`. -/
def httpEnd (code : Nat) (hints : List String) : OErr :=
  match classifyOllama code hints with
  | .malformedToolCall => .malformedToolCall
  | .perMinuteLimit => .net .perMinute
  | .contextOverflow => .net .overflow
  | _ => .net .inference

/-- The inherited `_post_once` with Ollama's `_raise_for_http_error`: the status is checked for
a transient code first; everything that is not an HTTP status is `Network.classifyOnce`. -/
def classifyOnceO (reached : Bool) : Failure → OOnce
  | .http code hints =>
    if code ∈ transientCodes then .transient (.net .inference) else .fail (httpEnd code hints)
  | f => match classifyOnce reached f with
    | .ok => .ok
    | .transient fin => .transient (.net fin)
    | .fail e => .fail (.net e)

def postOnceO (reached : Bool) : Attempt → OOnce × Bool
  | .ok => (.ok, true)
  | .failOpen f => (classifyOnceO reached f, reached)
  | .failRead f => (classifyOnceO true f, true)

structure ORun where
  result : Option OErr
  sleeps : List Nat
  attempts : Nat
  reached : Bool
  deriving DecidableEq, Repr, Inhabited

def opostGo (o : Nat → Attempt) : List (Option Nat) → Nat → Bool → ORun
  | [], i, r => ⟨some (.net .crash), [], i, r⟩
  | d :: ds, i, r =>
    match postOnceO r (o i) with
    | (.ok, r') => ⟨none, [], i + 1, r'⟩
    | (.fail e, r') => ⟨some e, [], i + 1, r'⟩
    | (.transient fin, r') =>
      match d with
      | none => ⟨some fin, [], i + 1, r'⟩
      | some s =>
        let rest := opostGo o ds (i + 1) r'
        { rest with sleeps := s :: rest.sleeps }

/-- `OllamaChatModel.complete`: the inherited `_post` loop over `_post_once`, which calls
Ollama's `_raise_for_http_error`. -/
@[py_mirror "logic.inference.ollama_chat.OllamaChatModel._raise_for_http_error"]
def opost (o : Nat → Attempt) (reached : Bool) : ORun := opostGo o schedule 0 reached

/-! ## The stream -/

/-- What the streaming `/api/chat` request does: what any request does (`net`), or, once
connected, an error line whose text holds `body`'s hint words. -/
inductive First
  | net (a : Attempt)
  | errorLine (body : List String)
  deriving DecidableEq, Repr, Inhabited

/-- The `except` clauses of `stream`. -/
def ostreamFail (reached : Bool) (f : Failure) (o : Nat → Attempt) : Option OErr :=
  match f with
  | .http code hints =>
    if code ∈ transientCodes then (opost o reached).result else some (httpEnd code hints)
  | .os e w => if isTransient reached e w then (opost o reached).result else some (.net .unreachable)
  | .protocol _ _ => (opost o reached).result
  | .badJson => none   -- `_parse_ndjson_line` skips it

/-- An error line, as `absorb` raises it; `_RateLimitedInStream` is caught and falls back. -/
def errorLineEnd (body : List String) (o : Nat → Attempt) : Option OErr :=
  match classifyInStream body with
  | .rateLimited => (opost o true).result
  | .malformedToolCall => some .malformedToolCall
  | .contextOverflow => some (.net .overflow)
  | _ => some (.net .inference)

@[py_mirror "logic.inference.ollama_chat.OllamaChatModel.stream"
  "logic.inference.ollama_chat._RateLimitedInStream"]
def ostream (reached : Bool) (first : First) (o : Nat → Attempt) : Option OErr :=
  match first with
  | .net .ok => none
  | .net (.failOpen f) => ostreamFail reached f o
  | .net (.failRead f) => ostreamFail true f o
  | .errorLine body => errorLineEnd body o   -- `urlopen` returned: `_reached` is set

/-! ## The retried request agrees with the OpenAI-compatible one away from refusals -/

/-- Attempt `a` is not a non-transient HTTP status: the only place the two clients'
`_post_once` differ. -/
def NoRefusal (a : Attempt) : Prop :=
  ∀ f code hints, (a = .failOpen f ∨ a = .failRead f) → f = .http code hints → code ∈ transientCodes

def liftOnce : Once → OOnce
  | .ok => .ok
  | .transient fin => .transient (.net fin)
  | .fail e => .fail (.net e)

theorem classifyOnceO_agrees (r : Bool) (f : Failure)
    (h : ∀ code hints, f = .http code hints → code ∈ transientCodes) :
    classifyOnceO r f = liftOnce (classifyOnce r f) := by
  cases f with
  | http code hints =>
    have hc := h code hints rfl
    simp [classifyOnceO, classifyOnce, hc, liftOnce]
  | os e w => simp only [classifyOnceO]; cases classifyOnce r (.os e w) <;> rfl
  | protocol d m => simp only [classifyOnceO]; cases classifyOnce r (.protocol d m) <;> rfl
  | badJson => simp only [classifyOnceO]; cases classifyOnce r .badJson <;> rfl

theorem postOnceO_agrees (r : Bool) (a : Attempt) (h : NoRefusal a) :
    postOnceO r a = (liftOnce (postOnce r a).1, (postOnce r a).2) := by
  cases a with
  | ok => rfl
  | failOpen f =>
    simp only [postOnceO, postOnce]
    rw [classifyOnceO_agrees r f (fun c hs hf => h f c hs (.inl rfl) hf)]
  | failRead f =>
    simp only [postOnceO, postOnce]
    rw [classifyOnceO_agrees true f (fun c hs hf => h f c hs (.inr rfl) hf)]

theorem opostGo_agrees (o : Nat → Attempt) (ho : ∀ i, NoRefusal (o i)) (ds : List (Option Nat)) :
    ∀ (i : Nat) (r : Bool),
      (opostGo o ds i r).result = (postGo o ds i r).result.map .net ∧
      (opostGo o ds i r).sleeps = (postGo o ds i r).sleeps ∧
      (opostGo o ds i r).attempts = (postGo o ds i r).attempts := by
  induction ds with
  | nil => intro i r; simp [opostGo, postGo]
  | cons d ds ih =>
    intro i r
    rw [postGo_cons]
    simp only [opostGo]
    rw [postOnceO_agrees r (o i) (ho i)]
    generalize postOnce r (o i) = p
    rcases p with ⟨once, r'⟩
    cases once with
    | ok => simp [liftOnce]
    | fail e => simp [liftOnce]
    | transient fin =>
      cases d with
      | none => simp [liftOnce]
      | some s =>
        have := ih (i + 1) r'
        simp [liftOnce, this]

/-- Away from a non-transient status, Ollama's retried request ends as the OpenAI-compatible
one does, after the same waits and the same number of attempts. -/
theorem opost_agrees (o : Nat → Attempt) (ho : ∀ i, NoRefusal (o i)) (r : Bool) :
    (opost o r).result = (post o r).result.map .net ∧ (opost o r).sleeps = (post o r).sleeps ∧
    (opost o r).attempts = (post o r).attempts :=
  opostGo_agrees o ho schedule 0 r

/-! ## DR-079.c9: the stream's failures -/

/-- DR-079 (amended for #13): "Its `stream` handles a failure as the OpenAI-compatible `stream`
does: a transient status, a dropped connection or an HTTP protocol error falls back to the retried
non-streaming request, and any other network error ends the run with `InferenceTimeoutError`."
Each case, on opening or part-way through the body; and, for every such first failure and every
retried request free of refusals, the same ending as `Network.stream`. -/
@[dr_claim "DR-079.c9"]
theorem stream_failures_as_openai (r : Bool) (o : Nat → Attempt) :
    -- a transient status falls back
    (∀ code hints, code ∈ transientCodes →
      ostream r (.net (.failOpen (.http code hints))) o = (opost o r).result) ∧
    -- a dropped connection falls back (`_is_transient`: on opening, or while reading)
    (∀ e w, isTransient r e w = true →
      ostream r (.net (.failOpen (.os e w))) o = (opost o r).result) ∧
    (∀ e w, isTransient true e w = true →
      ostream r (.net (.failRead (.os e w))) o = (opost o true).result) ∧
    -- an HTTP protocol error falls back
    (∀ d m, ostream r (.net (.failOpen (.protocol d m))) o = (opost o r).result ∧
      ostream r (.net (.failRead (.protocol d m))) o = (opost o true).result) ∧
    -- any other network error is `InferenceTimeoutError`, at once
    (∀ e w, isTransient r e w = false →
      ostream r (.net (.failOpen (.os e w))) o = some (.net .unreachable)) ∧
    (∀ e w, isTransient true e w = false →
      ostream r (.net (.failRead (.os e w))) o = some (.net .unreachable)) ∧
    -- as the OpenAI-compatible `stream` does
    ((∀ i, NoRefusal (o i)) → ∀ a : Attempt, NoRefusal a →
      ostream r (.net a) o = (stream r a o).map .net) := by
  refine ⟨fun code hints h => ?_, fun e w h => ?_, fun e w h => ?_, fun d m => ?_,
    fun e w h => ?_, fun e w h => ?_, fun ho a ha => ?_⟩
  · simp [ostream, ostreamFail, h]
  · simp [ostream, ostreamFail, h]
  · simp [ostream, ostreamFail, h]
  · simp [ostream, ostreamFail]
  · simp [ostream, ostreamFail, h]
  · simp [ostream, ostreamFail, h]
  · have hp := fun r => (opost_agrees o ho r).1
    have hf : ∀ r f, (∀ code hints, f = .http code hints → code ∈ transientCodes) →
        ostreamFail r f o = (streamFail r f o).map .net := by
      intro r f hf
      cases f with
      | http code hints =>
        have hc := hf code hints rfl
        simp [ostreamFail, streamFail, hc, hp]
      | os e w => simp only [ostreamFail, streamFail]; split <;> simp [hp]
      | protocol d m => simp [ostreamFail, streamFail, hp]
      | badJson => simp [ostreamFail, streamFail]
    cases a with
    | ok => simp [ostream, stream]
    | failOpen f => exact hf r f (fun c hs he => ha f c hs (.inl rfl) he)
    | failRead f => exact hf true f (fun c hs he => ha f c hs (.inr rfl) he)

/-- The real difference: on a non-transient status that is no overflow, rate limit or tool-call
error, Ollama's `stream` raises `InferenceError` at once, where the OpenAI-compatible one falls back
to the retried request, which here succeeds. -/
theorem differs_on_non_transient_status :
    ostream false (.net (.failOpen (.http 500 []))) (fun _ => .ok) = some (.net .inference) ∧
    stream false (.failOpen (.http 500 [])) (fun _ => .ok) = none := by decide +kernel

/-- The dropped TLS connection of DR-078 and a body cut short, part-way through an Ollama
stream: both recovered by the retried request. -/
example : ostream false (.net (.failRead (.os realSslEof false))) (fun _ => .ok) = none ∧
    ostream false (.net (.failRead (.protocol true "IncompleteRead"))) (fun _ => .ok) = none ∧
    ostream false (.net (.failOpen (.http 429 ["rate limit"])))
      (fun i => if i = 0 then .failOpen (.http 429 ["rate limit"]) else .ok) = none := by
  decide +kernel

/-! ## DR-079.c11: a rate limit inside the stream -/

/-- DR-079 (amended for #43): "An error Ollama sends inside a stream whose text holds "rate limit"
is retried like a 429": the stream falls back to the retried request, exactly as a 429 from the
endpoint that answered it does, and that request waits and tries again on a 429. The text is
read as Ollama's client reads every error, a tool-call parse error first (DR-039, as the same
amendment says for a 413); `in_stream_tool_call_first` is what such a text does. -/
@[dr_claim "DR-079.c11"]
theorem in_stream_rate_limit_like_429 (body hints : List String) (o : Nat → Attempt)
    (h : body.contains "rate limit")
    (ht : contains body ["xml syntax error", "tool call", "parsing tool", "parse tool"] = false) :
    ostream true (.errorLine body) o = (opost o true).result ∧
    ostream true (.errorLine body) o = ostream true (.net (.failOpen (.http 429 hints))) o ∧
    (o 0 = .failOpen (.http 429 hints) →
      (opost o true).sleeps.head? = some 5 ∧ 2 ≤ (opost o true).attempts) := by
  have hc : classifyInStream body = .rateLimited := Retry.in_stream_rate_limit_retried body h ht
  have h429 : (429 : Nat) ∈ transientCodes := by decide
  refine ⟨by simp [ostream, errorLineEnd, hc], by simp [ostream, errorLineEnd, ostreamFail, hc, h429],
    fun h0 => ?_⟩
  have hs : opost o true =
      opostGo o (some 5 :: (retryDelays.drop 1).map some ++ [none]) 0 true := rfl
  rw [hs, List.cons_append, opostGo]
  simp only [postOnceO, h0, classifyOnceO, h429, ite_true]
  refine ⟨rfl, ?_⟩
  have key : ∀ (ds : List (Option Nat)) (i : Nat) (r : Bool), none ∈ ds →
      i + 1 ≤ (opostGo o ds i r).attempts := by
    intro ds
    induction ds with
    | nil => intro i r h; simp at h
    | cons d ds ih =>
      intro i r hn
      simp only [opostGo]
      generalize postOnceO r (o i) = p
      rcases p with ⟨once, r'⟩
      cases once with
      | ok => simp
      | fail e => simp
      | transient fin =>
        cases d with
        | none => simp
        | some s =>
          have : none ∈ ds := by simpa using hn
          have := ih (i + 1) r' this
          simp only; omega
  have := key (List.map some (List.drop 1 retryDelays) ++ [none]) (0 + 1) true (by simp)
  simpa [retryDelays] using this

/-- An error line naming a tool-call parse error is a `MalformedToolCallError`, even if it also
says "rate limit"; one with neither falls through to the context hints, as before #43. -/
theorem in_stream_tool_call_first (o : Nat → Attempt) :
    ostream true (.errorLine ["rate limit", "tool call"]) o = some .malformedToolCall ∧
    ostream true (.errorLine ["exceed"]) o = some (.net .overflow) ∧
    ostream true (.errorLine ["nope"]) o = some (.net .inference) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [ostream, errorLineEnd, classifyInStream, contains]

end AutoSE.Providers.OllamaStream
