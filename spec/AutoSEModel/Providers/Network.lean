/-
Retrying a failed request to the OpenAI-compatible endpoint (DR-078, DR-079, DR-082):
`src/logic/inference/openai_compatible.py`'s `_is_connection_failure`, `_is_name_lookup_failure`,
`_is_network_change`, `OpenAICompatibleChatModel._is_transient`, `_post_once`, `_post` and
`stream`, and how `tui/headless.py`'s `run_headless` ends a run that failed.

An exception is abstracted to what the code decides on: its class (`ExcType`), its errno, its
message, whether it arrives raw or as a `URLError`'s `.reason`, and, for an `ssl.SSLError` the
`ssl` module raised itself, the `.reason` *attribute* that module sets on it (an OpenSSL reason
code such as `"UNEXPECTED_EOF_WHILE_READING"`). The code classifies `_unwrap(exc)`: a `URLError`'s
reason, else the exception itself, so that attribute is never what a raw `SSLError` is classified
by (before #41 it was: the code read `getattr(exc, "reason", exc)`).

The network is an oracle: attempt `i` of a request answers (`ok`), fails while connecting
(`failOpen`), or fails after `urlopen` returned, while the body is read (`failRead`; by then
`_reached` is already set). `time.sleep` is recorded, not performed.
-/
import AutoSEModel.Trace
import AutoSEModel.Retry

namespace AutoSE.Providers.Network
open AutoSE.Retry (classifyOpenAI contextCodes Classified)

/-! ## Exceptions -/

/-- The Python class of the exception (or of the `URLError`'s reason). -/
inductive ExcType
  | refused | reset | aborted | brokenPipe   -- the four `ConnectionError` subclasses
  | sslEOF | sslCert | sslOther              -- `ssl.SSLEOFError`, `SSLCertVerificationError`, `SSLError`
  | gaierror                                  -- `socket.gaierror`: a failed name lookup
  | timeout                                   -- `TimeoutError` (`socket.timeout`)
  | plain                                     -- any other `OSError`
  deriving DecidableEq, Repr, Inhabited

/-- The errno values the code looks at (`_NETWORK_CHANGED_ERRNOS`) and a few others. -/
inductive Errno
  | eaddrnotavail | enetdown | enetreset | ehostdown | eio | enetunreach | ehostunreach | other
  deriving DecidableEq, Repr, Inhabited

structure OsErr where
  ty : ExcType
  errno : Errno := .other
  msg : String
  /-- The `.reason` attribute of an `SSLError` raised by the `ssl` module; `none` when the
  exception has no such attribute (one built by hand). -/
  sslReason : Option String := none
  deriving DecidableEq, Repr, Inhabited

def ExcType.isSSL : ExcType → Bool
  | .sslEOF | .sslCert | .sslOther => true
  | _ => false

/-- What `_unwrap` yields: an exception, or a plain string (a `URLError` built from a string;
never produced here, as the network only raises exceptions). -/
inductive Reason
  | exc (e : OsErr)
  | text (s : String)

/-- `_unwrap`: the `URLError`'s reason when wrapped, else the exception itself. Either way it
is `e`; its own `.reason` attribute (`sslReason`) is not read (#41). -/
@[py_mirror "logic.inference.openai_compatible._unwrap"]
def reasonOf (e : OsErr) (_wrapped : Bool) : Reason := .exc e

/-! ## Text matching (`needle in str(reason).lower()`) -/

def lower (s : String) : List Char := s.toList.map Char.toLower

def isInfix (n : List Char) : List Char → Bool
  | [] => n.isEmpty
  | c :: cs => n.isPrefixOf (c :: cs) || isInfix n cs

def needles : List String :=
  ["connection refused", "connection reset", "network is unreachable", "remote end closed",
   "no route to host", "broken pipe", "eof occurred in violation of protocol"]

/-- The text fallback of `_is_connection_failure`. `str()` of an `OSError` with an errno is
`"[Errno N] msg"`; that prefix holds no needle, so the message alone decides. -/
def textHits (s : String) : Bool := needles.any fun n => isInfix n.toList (lower s)

def isConnTy : ExcType → Bool
  | .refused | .reset | .aborted | .brokenPipe | .sslEOF => true
  | _ => false

@[py_mirror "logic.inference.openai_compatible._is_connection_failure"]
def isConnectionFailure (e : OsErr) (wrapped : Bool) : Bool :=
  match reasonOf e wrapped with
  | .exc r => isConnTy r.ty || textHits r.msg
  | .text s => textHits s

@[py_mirror "logic.inference.openai_compatible._is_name_lookup_failure"]
def isNameLookup (e : OsErr) (wrapped : Bool) : Bool :=
  match reasonOf e wrapped with
  | .exc r => r.ty == .gaierror
  | .text _ => false

def netChanged : List Errno := [.eaddrnotavail, .enetdown, .enetreset, .ehostdown]

@[py_mirror "logic.inference.openai_compatible._is_network_change"]
def isNetworkChange (e : OsErr) (wrapped : Bool) : Bool :=
  match reasonOf e wrapped with
  | .exc r => netChanged.contains r.errno
  | .text _ => false

@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._is_transient"]
def isTransient (reached : Bool) (e : OsErr) (wrapped : Bool) : Bool :=
  isConnectionFailure e wrapped || (reached && (isNameLookup e wrapped || isNetworkChange e wrapped))

/-! ## One request -/

inductive Failure
  | http (code : Nat) (hints : List String)  -- `urllib.error.HTTPError`, body as its hint words
  | os (e : OsErr) (wrapped : Bool)           -- an `OSError`, raw or as a `URLError`'s reason
  /-- An `http.client.HTTPException` that is not an `OSError`: `IncompleteRead` (`dropped`: the
  server closed before the body it announced was sent) or another, such as `BadStatusLine`. -/
  | protocol (dropped : Bool) (msg : String)
  | badJson     -- a body that is not a JSON object
  deriving DecidableEq, Repr, Inhabited

inductive Attempt
  | ok
  | failOpen (f : Failure)
  | failRead (f : Failure)
  deriving DecidableEq, Repr, Inhabited

/-- How a call ends. -/
inductive Err
  | overflow      -- `ProviderContextLengthError`
  | perMinute     -- `ProviderRateLimitError`: a 413 marked `rate_limit_exceeded` (#43)
  | inference     -- any other `InferenceError`
  | unreachable   -- `InferenceTimeoutError("could not reach the inference backend …")`
  | crash         -- an exception that is not AutoSE's own: a traceback
  deriving DecidableEq, Repr, Inhabited

inductive Once
  | ok
  | transient (final : Err)   -- `_TransientInferenceError(final)`
  | fail (e : Err)
  deriving DecidableEq, Repr, Inhabited

/-- `_TRANSIENT_HTTP_CODES`. -/
def transientCodes : List Nat := [429, 502, 503, 504]

/-- `_is_transient` of an `HTTPException`: `_unwrap` returns it, it is a connection failure by
type if it is an `IncompleteRead`, else by its text; it is never a name lookup or a network change,
which need an `OSError` (#42). -/
def protocolTransient (dropped : Bool) (msg : String) : Bool := dropped || textHits msg

def classifyOnce (reached : Bool) : Failure → Once
  | .http code hints =>
    if code ∈ transientCodes then .transient .inference
    else if classifyOpenAI code hints = .contextOverflow then .fail .overflow
    else if classifyOpenAI code hints = .perMinuteLimit then .fail .perMinute
    else .fail .inference
  | .os e w => if isTransient reached e w then .transient .unreachable else .fail .unreachable
  | .protocol d m => if protocolTransient d m then .transient .unreachable else .fail .unreachable
  | .badJson => .fail .inference

/-- `_post_once`, with the `_reached` flag it leaves behind. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._post_once"
  "logic.inference.openai_compatible.OpenAICompatibleChatModel._unreachable_message"]
def postOnce (reached : Bool) : Attempt → Once × Bool
  | .ok => (.ok, true)
  | .failOpen f => (classifyOnce reached f, reached)
  | .failRead f => (classifyOnce true f, true)

/-! ## The retry loop -/

/-- `_TRANSIENT_RETRY_DELAYS`. -/
def retryDelays : List Nat := [5, 10, 20, 40, 60, 60, 60, 60, 120, 120, 120, 120, 120]

/-- `for delay in (*_TRANSIENT_RETRY_DELAYS, None)`. -/
def schedule : List (Option Nat) := retryDelays.map some ++ [none]

structure PostRun where
  result : Option Err      -- `none`: a response came back
  sleeps : List Nat
  attempts : Nat
  reached : Bool
  deriving DecidableEq, Repr, Inhabited

def postGo (o : Nat → Attempt) : List (Option Nat) → Nat → Bool → PostRun
  | [], i, r => ⟨some .crash, [], i, r⟩   -- `raise AssertionError("unreachable")`: never taken
  | d :: ds, i, r =>
    match postOnce r (o i) with
    | (.ok, r') => ⟨none, [], i + 1, r'⟩
    | (.fail e, r') => ⟨some e, [], i + 1, r'⟩
    | (.transient fin, r') =>
      match d with
      | none => ⟨some fin, [], i + 1, r'⟩
      | some s =>
        let rest := postGo o ds (i + 1) r'
        { rest with sleeps := s :: rest.sleeps }

@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._post"
  "logic.inference.openai_compatible.OpenAICompatibleChatModel.complete"]
def post (o : Nat → Attempt) (reached : Bool) : PostRun := postGo o schedule 0 reached

/-! ## Streaming

`stream` makes one streaming request (`first`); on a failure it either raises or falls back to
`complete`, whose attempts are the oracle `o`. SSE lines that do not parse are skipped, so a
`badJson` never reaches `stream`'s handlers. -/

def streamFail (reached : Bool) (f : Failure) (o : Nat → Attempt) : Option Err :=
  match f with
  | .http code hints =>
    if code ∉ transientCodes ∧ classifyOpenAI code hints = .contextOverflow then some .overflow
    else if code ∉ transientCodes ∧ classifyOpenAI code hints = .perMinuteLimit then some .perMinute
    else (post o reached).result
  | .os e w => if isTransient reached e w then (post o reached).result else some .unreachable
  | .protocol _ _ => (post o reached).result   -- any protocol error falls back (#42)
  | .badJson => none

@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel.stream"]
def stream (reached : Bool) (first : Attempt) (o : Nat → Attempt) : Option Err :=
  match first with
  | .ok => none
  | .failOpen f => streamFail reached f o
  | .failRead f => streamFail true f o

/-! ## How a headless run ends (`run_headless`) -/

inductive RunEnd
  | finished (succeeded : Bool)
  | autoseError    -- an `AutoSEError` left `session.run`
  | interrupted    -- `KeyboardInterrupt`
  | foreign        -- any other exception: reported, then raised again (a traceback)
  deriving DecidableEq, Repr, Inhabited

structure Ending where
  lastLine : Option String   -- the type of the last JSON line written, if any
  closed : Bool              -- `session.close()` ran (the `finally`)
  exit : Nat
  deriving DecidableEq, Repr, Inhabited

@[py_mirror "tui.headless.run_headless"]
def headless : RunEnd → Ending
  | .finished s => ⟨some "result", true, if s then 0 else 1⟩
  | .autoseError | .interrupted => ⟨some "error", true, 1⟩
  -- the `finally` runs, then the `error` line (since #34); the exception is raised again, so
  -- Python exits 1 with a traceback
  | .foreign => ⟨some "error", true, 1⟩

/-- How a failed request reaches the adapter: AutoSE's errors are `AutoSEError`s. -/
def runEndOf : Option Err → RunEnd
  | none => .finished true
  | some .crash => .foreign
  | some _ => .autoseError

/-! ## General lemmas -/

theorem postGo_cons (o : Nat → Attempt) (d : Option Nat) (ds : List (Option Nat)) (i : Nat)
    (r : Bool) : postGo o (d :: ds) i r =
      match postOnce r (o i) with
      | (.ok, r') => ⟨none, [], i + 1, r'⟩
      | (.fail e, r') => ⟨some e, [], i + 1, r'⟩
      | (.transient fin, r') =>
        match d with
        | none => ⟨some fin, [], i + 1, r'⟩
        | some s =>
          let rest := postGo o ds (i + 1) r'
          { rest with sleeps := s :: rest.sleeps } := by
  rfl

theorem postGo_attempts (o : Nat → Attempt) (ds : List (Option Nat)) :
    ∀ (i : Nat) (r : Bool), i + min ds.length 1 ≤ (postGo o ds i r).attempts ∧
      (postGo o ds i r).attempts ≤ i + ds.length := by
  induction ds with
  | nil => intro i r; simp [postGo]
  | cons d ds ih =>
    intro i r
    rw [postGo_cons]
    generalize postOnce r (o i) = p
    rcases p with ⟨once, r'⟩
    cases once with
    | ok => simp
    | fail e => simp
    | transient fin =>
      cases d with
      | none => simp
      | some s =>
        have := ih (i + 1) r'
        simp only [List.length_cons]
        omega

theorem postGo_sleeps (o : Nat → Attempt) (ds : List (Option Nat)) :
    ∀ (i : Nat) (r : Bool), (postGo o ds i r).sleeps.sum ≤ (ds.filterMap id).sum := by
  induction ds with
  | nil => intro i r; simp [postGo]
  | cons d ds ih =>
    intro i r
    rw [postGo_cons]
    generalize postOnce r (o i) = p
    rcases p with ⟨once, r'⟩
    cases once with
    | ok => simp
    | fail e => simp
    | transient fin =>
      cases d with
      | none => simp
      | some s => have := ih (i + 1) r'; simp; omega

theorem post_unfold (o : Nat → Attempt) (r : Bool) :
    post o r = postGo o (some 5 :: (retryDelays.drop 1).map some ++ [none]) 0 r := rfl

/-- An attempt that is not worth retrying ends the request on the first try, with no wait. -/
theorem fails_at_once (o : Nat → Attempt) (r : Bool) (f : Failure) (e : Err)
    (h0 : o 0 = .failOpen f) (hf : classifyOnce r f = .fail e) :
    post o r = ⟨some e, [], 1, r⟩ := by
  rw [post_unfold, List.cons_append, postGo_cons]; simp [postOnce, h0, hf]

theorem fails_at_once_read (o : Nat → Attempt) (r : Bool) (f : Failure) (e : Err)
    (h0 : o 0 = .failRead f) (hf : classifyOnce true f = .fail e) :
    post o r = ⟨some e, [], 1, true⟩ := by
  rw [post_unfold, List.cons_append, postGo_cons]; simp [postOnce, h0, hf]

/-- A transient first attempt is followed by a 5-second wait and a second attempt. -/
theorem transient_is_retried (o : Nat → Attempt) (r : Bool) (f : Failure) (fin : Err)
    (h0 : o 0 = .failOpen f) (hf : classifyOnce r f = .transient fin) :
    (post o r).sleeps.head? = some 5 ∧ 2 ≤ (post o r).attempts := by
  rw [post_unfold, List.cons_append, postGo_cons]
  simp only [postOnce, h0, hf]
  refine ⟨rfl, ?_⟩
  have := (postGo_attempts o (List.map some (List.drop 1 retryDelays) ++ [none]) (0 + 1) r).1
  simpa [retryDelays] using this

/-! ## DR-078 / DR-082: the backoff, and a read timeout -/

/-- The backoff is `_TRANSIENT_RETRY_DELAYS` (915 s, about 15 minutes, over at most 14
attempts), and a read timeout, which matches no needle, is never retried: it raises
`InferenceTimeoutError` on its first attempt, connected or not. -/
@[dr_claim "DR-078.c1" "DR-082.c7"]
theorem backoff_unchanged_and_timeout_not_retried :
    retryDelays.sum = 915 ∧
    (∀ o r, (post o r).attempts ≤ 14 ∧ (post o r).sleeps.sum ≤ 915) ∧
    (∀ o r (e : OsErr) w, e.ty = .timeout → e.errno = .other → textHits e.msg = false →
      o 0 = .failOpen (.os e w) → post o r = ⟨some .unreachable, [], 1, r⟩) ∧
    (∀ o r (e : OsErr) w, e.ty = .timeout → e.errno = .other → textHits e.msg = false →
      o 0 = .failRead (.os e w) → post o r = ⟨some .unreachable, [], 1, true⟩) := by
  refine ⟨by decide, fun o r => ⟨?_, ?_⟩, ?_, ?_⟩
  · have := (postGo_attempts o schedule 0 r).2; simpa [post, schedule, retryDelays] using this
  · have := postGo_sleeps o schedule 0 r; simpa [post, schedule, retryDelays] using this
  · intro o r e w hty her ht h0
    apply fails_at_once o r _ _ h0
    simp [classifyOnce, isTransient, isConnectionFailure, isNameLookup, isNetworkChange,
      reasonOf, isConnTy, netChanged, hty, her, ht]
  · intro o r e w hty her ht h0
    apply fails_at_once_read o r _ _ h0
    simp [classifyOnce, isTransient, isConnectionFailure, isNameLookup, isNetworkChange,
      reasonOf, isConnTy, netChanged, hty, her, ht]

/-! ## DR-078: a dropped TLS connection -/

/-- What the `ssl` module raises when the peer closes a TLS connection without a shutdown
(OpenSSL 3, checked in Python with an in-memory `SSLObject`). -/
def realSslEof : OsErr :=
  { ty := .sslEOF,
    msg := "[SSL: UNEXPECTED_EOF_WHILE_READING] EOF occurred in violation of protocol (_ssl.c:1032)",
    sslReason := some "UNEXPECTED_EOF_WHILE_READING" }

/-- DR-078: an `SSLEOFError` is matched by type, raw or as a `URLError`'s `.reason`, whatever
`.reason` attribute the `ssl` module set on it and whether the endpoint has answered; and any
message holding the fallback text is matched too. Before #41 the raw drop (`realSslEof`, the one
that arrives while the body is read) was classified by its OpenSSL reason code and missed. -/
@[dr_claim "DR-078.c2"]
theorem ssl_eof_is_a_connection_failure :
    (∀ (e : OsErr) (r w : Bool), e.ty = .sslEOF →
      isConnectionFailure e w = true ∧ isTransient r e w = true) ∧
    (∀ (e : OsErr) (w : Bool),
      isInfix "eof occurred in violation of protocol".toList (lower e.msg) = true →
      isConnectionFailure e w = true) ∧
    isConnectionFailure realSslEof false = true := by
  refine ⟨fun e r w h => ?_, fun e w h => ?_, by decide +kernel⟩
  · have hc : isConnectionFailure e w = true := by simp [isConnectionFailure, reasonOf, isConnTy, h]
    exact ⟨hc, by simp [isTransient, hc]⟩
  · simp only [isConnectionFailure, reasonOf]
    have : textHits e.msg = true := by
      exact List.any_eq_true.mpr ⟨"eof occurred in violation of protocol", by simp [needles], h⟩
    simp [this]

/-- …so a TLS drop part-way through a stream falls back to the retried non-streaming request,
and on the non-streaming path the same drop is retried after the first wait. -/
@[dr_claim "DR-078.c3"]
theorem dropped_tls_stream_falls_back :
    stream false (.failRead (.os realSslEof false)) (fun _ => .ok) = none ∧
    post (fun i => if i = 0 then .failRead (.os realSslEof false) else .ok) false
      = ⟨none, [5], 2, true⟩ := by decide +kernel

/-- A certificate that fails verification is not retried, raw or wrapped, whatever the flag:
its message and its OpenSSL reason hold no needle. -/
@[dr_claim "DR-078.c4"]
theorem cert_failure_fails_at_once (o : Nat → Attempt) (r w : Bool) (msg : String)
    (attr : Option String) (er : Errno) (hmsg : textHits msg = false)
    (hattr : ∀ s, attr = some s → textHits s = false) (her : netChanged.contains er = false)
    (h0 : o 0 = .failOpen (.os { ty := .sslCert, errno := er, msg, sslReason := attr } w)) :
    post o r = ⟨some .unreachable, [], 1, r⟩ := by
  apply fails_at_once o r _ _ h0
  cases w <;> cases attr <;>
    simp_all [classifyOnce, isTransient, isConnectionFailure, isNameLookup, isNetworkChange,
      reasonOf, isConnTy]

/-- A lost name lookup fails at once until the endpoint has answered, and is retried after. -/
@[dr_claim "DR-078.c5"]
theorem name_lookup_retried_only_once_reached (e : OsErr) (w : Bool)
    (hty : e.ty = .gaierror) (hmsg : textHits e.msg = false) :
    isTransient false e w = false ∧ isTransient true e w = true ∧
    (∀ o, o 0 = .failOpen (.os e w) → post o false = ⟨some .unreachable, [], 1, false⟩) ∧
    (∀ o, o 0 = .failOpen (.os e w) → (post o true).sleeps.head? = some 5) := by
  have h1 : isTransient false e w = false := by
    cases w <;> simp [isTransient, isConnectionFailure, reasonOf, isConnTy, hty, hmsg]
  have h2 : isTransient true e w = true := by
    cases w <;> simp [isTransient, isNameLookup, reasonOf, hty]
  refine ⟨h1, h2, fun o h0 => ?_, fun o h0 => ?_⟩
  · exact fails_at_once o false _ _ h0 (by simp [classifyOnce, h1])
  · exact (transient_is_retried o true _ .unreachable h0 (by simp [classifyOnce, h2])).1

/-- Both paths decide "retry or raise" for an `OSError` by `_is_transient` and nothing else.
(`tests/model/test_differential_providers.py` checks from the source that the three low-level
classifiers are called only from `_is_transient`, and that `_post_once` and `stream` call it.) -/
@[dr_claim "DR-078.c6"]
theorem one_place_decides (r w : Bool) (e : OsErr) (o : Nat → Attempt) :
    (postOnce r (.failOpen (.os e w))).1 =
      (if isTransient r e w then .transient .unreachable else .fail .unreachable) ∧
    stream r (.failOpen (.os e w)) o =
      (if isTransient r e w then (post o r).result else some .unreachable) := by
  simp [postOnce, classifyOnce, stream, streamFail]

/-- The callers of the low-level classifiers in `openai_compatible.py`, as the source has them
(function → the classifiers it calls). Recomputed from the source by a test. -/
def classifierCalls : List (String × List String) :=
  [("_is_transient", ["_is_connection_failure", "_is_name_lookup_failure", "_is_network_change"]),
   ("stream", ["_is_transient"]),
   ("_post_once", ["_is_transient"])]

theorem classifier_calls_go_through_is_transient :
    (∀ p ∈ classifierCalls, p.1 ≠ "_is_transient" → p.2 = ["_is_transient"]) ∧
    ("stream", ["_is_transient"]) ∈ classifierCalls ∧
    ("_post_once", ["_is_transient"]) ∈ classifierCalls := by decide

/-! ## DR-079: the status decides first -/

@[dr_claim "DR-079.c2"]
theorem only_refusals_are_read (code : Nat) (hints : List String) (h : code ∉ contextCodes) :
    classifyOpenAI code hints = .other := by
  simp [classifyOpenAI, h]

/-- A transient status on the streaming path goes straight to the retried request. -/
@[dr_claim "DR-079.c3"]
theorem stream_transient_status_falls_back (r : Bool) (code : Nat) (hints : List String)
    (o : Nat → Attempt) (h : code ∈ transientCodes) :
    stream r (.failOpen (.http code hints)) o = (post o r).result ∧
    (postOnce r (.failOpen (.http code hints))).1 = .transient .inference := by
  simp [stream, streamFail, postOnce, classifyOnce, h]

/-- A refusal whose body names the context is a `ProviderContextLengthError`, streamed or not,
unless it is a 413 marked as a rate limit (#43, `rate_limit_never_overflow`). -/
@[dr_claim "DR-079.c4"]
theorem real_overflow_still_typed (r : Bool) (code : Nat) (hints : List String)
    (o : Nat → Attempt) (h : code ∈ contextCodes)
    (hh : Retry.contains hints ["context", "token", "length", "exceed", "maximum"] = true)
    (hr : Retry.perMinute code hints = false) :
    (postOnce r (.failOpen (.http code hints))).1 = .fail .overflow ∧
    stream r (.failOpen (.http code hints)) o = some .overflow := by
  have hc : code ∉ transientCodes := by
    simp [contextCodes] at h; simp [transientCodes]; omega
  have hk : classifyOpenAI code hints = .contextOverflow := by simp [classifyOpenAI, h, hh, hr]
  simp [postOnce, classifyOnce, stream, streamFail, hc, hk]

/-- Any other status, whatever its body says, ends as a generic `InferenceError`. -/
@[dr_claim "DR-079.c5"]
theorem other_status_is_generic (r : Bool) (code : Nat) (hints : List String)
    (h : code ∉ contextCodes) (ht : code ∉ transientCodes) :
    (postOnce r (.failOpen (.http code hints))).1 = .fail .inference ∧
    post (fun _ => .failOpen (.http code hints)) r = ⟨some .inference, [], 1, r⟩ ∧
    stream r (.failOpen (.http code hints)) (fun _ => .failOpen (.http code hints))
      = some .inference := by
  have hk : classifyOpenAI code hints = .other := by simp [classifyOpenAI, h]
  have h1 : classifyOnce r (.http code hints) = .fail .inference := by simp [classifyOnce, ht, hk]
  have hp := fails_at_once (fun _ => .failOpen (.http code hints)) r _ _ rfl h1
  refine ⟨by simp [postOnce, h1], hp, ?_⟩
  simp [stream, streamFail, ht, hk, hp]

/-- DR-014: a backend that refuses `stream: true` with any status that is not a context overflow
or a per-minute limit (for instance a 400 "streaming is not supported") gets the same request
again without streaming, through `complete`'s retry loop, so it stays usable: when that request
is answered, the call succeeds. -/
@[dr_claim "DR-014.c5"]
theorem refused_stream_falls_back (r : Bool) (code : Nat) (hints : List String)
    (o : Nat → Attempt) (h : classifyOpenAI code hints = .other) :
    stream r (.failOpen (.http code hints)) o = (post o r).result ∧
    (o 0 = .ok → stream r (.failOpen (.http code hints)) o = none) := by
  have hs : stream r (.failOpen (.http code hints)) o = (post o r).result := by
    by_cases ht : code ∈ transientCodes <;> simp [stream, streamFail, ht, h]
  refine ⟨hs, fun h0 => ?_⟩
  rw [hs]
  show (postGo o (retryDelays.map some ++ [none]) 0 r).result = none
  simp only [retryDelays, List.map, List.cons_append]
  simp [postGo, postOnce, h0]

/-- Groq's 413 body, as its hints: "token", "exceed" (in `rate_limit_exceeded`) and the code. -/
def groqTpm : List String := ["token", "exceed", "rate_limit_exceeded"]

/-- Before #43: Groq answers a request over its tokens-per-minute limit with 413 and a body whose
`code` is `rate_limit_exceeded` ("Request too large … on tokens per minute (TPM)"); a 413 holding
"token" was read as a context overflow, streamed or not. Kept as the record of the finding; no
longer tagged. -/
theorem tpm_rate_limit_read_as_overflow_before :
    Retry.classifyOpenAIBefore 413 groqTpm = .contextOverflow := by decide

/-- DR-079's title: "A Rate Limit Is Never Read as a Context Overflow". A 429 is never a context
overflow and is retried; a 413 whose body's `code` or `type` is `rate_limit_exceeded` is not one
either, whatever else its body holds: it ends as `ProviderRateLimitError` (`.perMinute`) after one
request, streamed or not. Inside an Ollama stream, a rate limit is
`Retry.in_stream_rate_limit_retried`. -/
@[dr_claim "DR-079.c7"]
theorem rate_limit_never_overflow (r : Bool) (hints : List String) (o : Nat → Attempt) :
    (classifyOpenAI 429 hints ≠ .contextOverflow ∧
      (postOnce r (.failOpen (.http 429 hints))).1 = .transient .inference) ∧
    (hints.contains "rate_limit_exceeded" →
      classifyOpenAI 413 hints ≠ .contextOverflow ∧
      (postOnce r (.failOpen (.http 413 hints))).1 = .fail .perMinute ∧
      stream r (.failOpen (.http 413 hints)) o = some .perMinute) := by
  refine ⟨⟨by simp [classifyOpenAI, contextCodes], by simp [postOnce, classifyOnce, transientCodes]⟩,
    fun hm => ?_⟩
  have hk : classifyOpenAI 413 hints = .perMinuteLimit := by
    have : "rate_limit_exceeded" ∈ hints := by simpa using hm
    simp [classifyOpenAI, contextCodes, Retry.perMinute, this]
  refine ⟨by simp [hk], ?_, ?_⟩
  · simp [postOnce, classifyOnce, transientCodes, hk]
  · simp [stream, streamFail, transientCodes, hk]

/-- The #43 input on both paths: one request, ended as a per-minute limit. -/
example : post (fun _ => .failOpen (.http 413 groqTpm)) false = ⟨some .perMinute, [], 1, false⟩ ∧
    stream false (.failOpen (.http 413 groqTpm)) (fun _ => .ok) = some .perMinute := by
  decide +kernel

/-! ## DR-082: broken pipes, a changed network, nothing escapes -/

def connErr (ty : ExcType) (msg : String) : OsErr := { ty, msg }

/-- Every `ConnectionError`, raw or wrapped, is retried whatever the flag; so is a message
saying "Broken pipe"; a broken pipe gets exactly a reset's backoff. -/
@[dr_claim "DR-082.c1"]
theorem any_connection_error_is_transient :
    (∀ (e : OsErr) r w, e.ty ∈ [.refused, .reset, .aborted, .brokenPipe] → isTransient r e w) ∧
    (∀ r w, isTransient r (connErr .plain "Broken pipe") w) ∧
    post (fun _ => .failOpen (.os (connErr .brokenPipe "Broken pipe") false)) false =
      post (fun _ => .failOpen (.os (connErr .reset "Connection reset by peer") false)) false ∧
    (post (fun _ => .failOpen (.os (connErr .brokenPipe "Broken pipe") false)) false).sleeps
      = retryDelays := by
  refine ⟨?_, ?_, by decide +kernel, by decide +kernel⟩
  · intro e r w h
    simp at h
    rcases h with h | h | h | h <;>
      cases w <;> simp [isTransient, isConnectionFailure, reasonOf, isConnTy, h]
  · intro r w; cases r <;> cases w <;> decide +kernel

/-- `_is_network_change` recognises the four errnos, raw or wrapped, and no other. -/
@[dr_claim "DR-082.c2"]
theorem network_change_errnos (e : OsErr) (w : Bool) (_h : e.ty = .plain) :
    isNetworkChange e w = netChanged.contains e.errno ∧
    netChanged = [.eaddrnotavail, .enetdown, .enetreset, .ehostdown] := by
  refine ⟨?_, rfl⟩
  cases w <;> simp [isNetworkChange, reasonOf]

/-- The four, with their Linux messages (`os.strerror`). -/
def netChangeErrors : List OsErr :=
  [{ ty := .plain, errno := .eaddrnotavail, msg := "Cannot assign requested address" },
   { ty := .plain, errno := .enetdown, msg := "Network is down" },
   { ty := .plain, errno := .enetreset, msg := "Network dropped connection on reset" },
   { ty := .plain, errno := .ehostdown, msg := "Host is down" }]

/-- Treated as a lost name lookup is: raised at once before the endpoint answered, retried
after. -/
@[dr_claim "DR-082.c3"]
theorem network_change_like_name_lookup :
    ∀ e ∈ netChangeErrors, ∀ w : Bool,
      isTransient false e w = false ∧ isTransient true e w = true := by decide +kernel

/-- Any `OSError`, on either path and either phase, goes through `_is_transient` and never
escapes unwrapped. -/
@[dr_claim "DR-082.c4"]
theorem any_oserror_is_classified (r w : Bool) (e : OsErr) (o : Nat → Attempt) :
    (postOnce r (.failOpen (.os e w))).1 =
      (if isTransient r e w then .transient .unreachable else .fail .unreachable) ∧
    (postOnce r (.failRead (.os e w))).1 =
      (if isTransient true e w then .transient .unreachable else .fail .unreachable) ∧
    stream r (.failRead (.os e w)) o =
      (if isTransient true e w then (post o true).result else some .unreachable) := by
  simp [postOnce, classifyOnce, stream, streamFail]

def onlyNetwork (o : Nat → Attempt) : Prop :=
  ∀ i, o i = .ok ∨ ∃ e w, o i = .failOpen (.os e w) ∨ o i = .failRead (.os e w)

theorem postOnce_network (r : Bool) (a : Attempt)
    (ha : a = .ok ∨ ∃ e w, a = .failOpen (.os e w) ∨ a = .failRead (.os e w)) :
    (postOnce r a).1 = .ok ∨ (postOnce r a).1 = .fail .unreachable ∨
      (postOnce r a).1 = .transient .unreachable := by
  rcases ha with h | ⟨e, w, h | h⟩ <;> subst h <;> simp [postOnce, classifyOnce] <;>
    split <;> simp

theorem postGo_network (o : Nat → Attempt) (ho : onlyNetwork o) (ds : List (Option Nat)) :
    ∀ (i : Nat) (r : Bool), none ∈ ds →
      (postGo o ds i r).result = none ∨ (postGo o ds i r).result = some .unreachable := by
  induction ds with
  | nil => intro i r h; simp at h
  | cons d ds ih =>
    intro i r hn
    rw [postGo_cons]
    have hp := postOnce_network r (o i) (ho i)
    generalize postOnce r (o i) = p at hp
    rcases p with ⟨once, r'⟩
    simp only at hp
    rcases hp with h | h | h <;> subst h
    · simp
    · simp
    · cases d with
      | none => simp
      | some s =>
        have : none ∈ ds := by simpa using hn
        simpa using ih (i + 1) r' this

/-- What is transient is retried; anything else is an `InferenceTimeoutError`. A request whose
every attempt either answers or fails with an `OSError` ends in a response or in that error. -/
@[dr_claim "DR-082.c5"]
theorem oserror_retried_or_timeout (r w : Bool) (e : OsErr) (o : Nat → Attempt)
    (ho : onlyNetwork o) :
    ((postOnce r (.failOpen (.os e w))).1 = .transient .unreachable ∨
      (postOnce r (.failOpen (.os e w))).1 = .fail .unreachable) ∧
    ((post o r).result = none ∨ (post o r).result = some .unreachable) := by
  refine ⟨by cases isTransient r e w <;> simp [postOnce, classifyOnce, *], ?_⟩
  exact postGo_network o ho schedule 0 r (by simp [schedule])

/-- An `InferenceTimeoutError` ends a headless run with an `error` line, the `finally`, and
exit 1. -/
@[dr_claim "DR-082.c6"]
theorem failed_run_ends_cleanly (x : Option Err) (h : x = some .unreachable ∨ x = some .inference
    ∨ x = some .overflow) :
    headless (runEndOf x) = ⟨some "error", true, 1⟩ := by
  rcases h with h | h | h <;> simp [h, runEndOf, headless]

/-- No attempt is classified as a crash: every failure is retried or ends in AutoSE's own error. -/
theorem classifyOnce_no_crash (r : Bool) (f : Failure) :
    classifyOnce r f ≠ .fail .crash ∧ classifyOnce r f ≠ .transient .crash := by
  cases f with
  | http code hints =>
    simp only [classifyOnce]
    by_cases h1 : code ∈ transientCodes <;> simp only [h1, ite_true, ite_false]
    · simp
    · by_cases h2 : classifyOpenAI code hints = .contextOverflow
      · simp [h2]
      · by_cases h3 : classifyOpenAI code hints = .perMinuteLimit <;> simp [h2, h3]
  | os e w => simp only [classifyOnce]; cases isTransient r e w <;> simp
  | protocol d m => simp only [classifyOnce]; cases protocolTransient d m <;> simp
  | badJson => simp [classifyOnce]

theorem postGo_no_crash (o : Nat → Attempt) (ds : List (Option Nat)) :
    ∀ (i : Nat) (r : Bool), none ∈ ds → (postGo o ds i r).result ≠ some .crash := by
  induction ds with
  | nil => intro i r h; simp at h
  | cons d ds ih =>
    intro i r hn
    rw [postGo_cons]
    have hc : ∀ a, (postOnce r a).1 ≠ .fail .crash ∧ (postOnce r a).1 ≠ .transient .crash := by
      intro a; cases a with
      | ok => simp [postOnce]
      | failOpen f => exact classifyOnce_no_crash r f
      | failRead f => exact classifyOnce_no_crash true f
    have h := hc (o i)
    generalize postOnce r (o i) = p at h
    rcases p with ⟨once, r'⟩
    cases once with
    | ok => simp
    | fail e => simp only at h ⊢; intro he; cases he; exact h.1 rfl
    | transient fin =>
      cases d with
      | none => simp only at h ⊢; intro he; cases he; exact h.2 rfl
      | some s =>
        have : none ∈ ds := by simpa using hn
        simpa using ih (i + 1) r' this

/-- "No network error escapes as a crash." Whatever each attempt does (an HTTP error, an
`OSError` raw or wrapped, a protocol error such as `IncompleteRead` or `BadStatusLine`, a body
that is not JSON), `complete` and `stream` end in a response or in AutoSE's own error, which a
headless run reports with an `error` line. Before #42 a protocol error reached the adapter as a
traceback; a body cut short (`IncompleteRead`) is now retried as the dropped connection it is. -/
@[dr_claim "DR-082.c8"]
theorem no_network_error_escapes (o : Nat → Attempt) (r : Bool) (first : Attempt) :
    (post o r).result ≠ some .crash ∧ stream r first o ≠ some .crash ∧
    (∀ x : Option Err, x ≠ some .crash → (headless (runEndOf x)).lastLine.isSome) := by
  have hp : ∀ r, (post o r).result ≠ some .crash := fun r =>
    postGo_no_crash o schedule 0 r (by simp [schedule])
  refine ⟨hp r, ?_, ?_⟩
  · cases first with
    | ok => simp [stream]
    | failOpen f | failRead f =>
      cases f with
      | http code hints =>
        simp only [stream, streamFail]; split
        · simp
        · split <;> simp [hp]
      | os e w => simp only [stream, streamFail]; split <;> simp [hp]
      | protocol d m => simp [stream, streamFail, hp]
      | badJson => simp [stream, streamFail]
  · intro x hx
    rcases x with _ | e
    · simp [runEndOf, headless]
    · cases e <;> simp_all [runEndOf, headless]

/-- A body cut short is retried like a reset; a protocol error with nothing to say it was a drop
fails at once with AutoSE's own error (#42). -/
@[dr_claim "DR-082.c9"]
theorem protocol_errors_classified (o : Nat → Attempt) (r : Bool) (m : String) :
    (o 0 = .failOpen (.protocol true m) →
      (post o r).sleeps.head? = some 5 ∧ 2 ≤ (post o r).attempts) ∧
    (textHits m = false → o 0 = .failOpen (.protocol false m) →
      post o r = ⟨some .unreachable, [], 1, r⟩) := by
  refine ⟨fun h0 => ?_, fun ht h0 => ?_⟩
  · exact transient_is_retried o r _ .unreachable h0 (by simp [classifyOnce, protocolTransient])
  · exact fails_at_once o r _ _ h0 (by simp [classifyOnce, protocolTransient, ht])

/-- A stream that meets a protocol error, at the start or part-way through, falls back to the
retried request; a one-off one is recovered from. -/
@[dr_claim "DR-082.c10"]
theorem stream_protocol_error_falls_back (r d : Bool) (m : String) (o : Nat → Attempt) :
    stream r (.failOpen (.protocol d m)) o = (post o r).result ∧
    stream r (.failRead (.protocol d m)) o = (post o true).result ∧
    stream false (.failOpen (.protocol false "garbage")) (fun _ => .ok) = none := by
  refine ⟨by simp [stream, streamFail], by simp [stream, streamFail], by decide +kernel⟩

theorem incomplete_read_retried :
    post (fun i => if i = 0 then .failRead (.protocol true "IncompleteRead(2 bytes read, 8 more expected)") else .ok) true
      = ⟨none, [5], 2, true⟩ ∧
    post (fun _ => .failOpen (.protocol false "garbage")) false = ⟨some .unreachable, [], 1, false⟩ := by
  decide +kernel

end AutoSE.Providers.Network
