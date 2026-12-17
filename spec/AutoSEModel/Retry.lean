/-
Classifying a provider's HTTP error (DR-079): `OpenAICompatibleChatModel._raise_for_http_error`
(`src/logic/inference/openai_compatible.py`) and its override in `OllamaChatModel`
(`src/logic/inference/ollama_chat.py`), which the `ollama` and `ollama-cloud` providers use.

A body is modelled as the list of hint substrings it contains (the code tests
`hint in body.lower()`, so "exceeded" contains the hint "exceed"). The string
`"rate_limit_exceeded"` in the list stands for a JSON error body whose `code` or `type` field is
`rate_limit_exceeded` (`_error_fields`, #43); such a body also holds the hint "exceed".
-/
import AutoSEModel.Trace

namespace AutoSE.Retry

inductive Classified where
  | contextOverflow      -- `ProviderContextLengthError`: ends the stage
  | malformedToolCall    -- `MalformedToolCallError`: retried in the call (DR-039)
  | perMinuteLimit       -- `ProviderRateLimitError`: a 413 rate limit, ends the run (#43)
  | rateLimited          -- `_RateLimitedInStream`: retried like a 429 (#43)
  | other                -- plain `InferenceError`
  deriving DecidableEq, Repr

/-- `_CONTEXT_ERROR_CODES` of the OpenAI-compatible client. -/
def contextCodes : List Nat := [400, 413, 422]

def contains (body : List String) (hints : List String) : Bool := hints.any (· ∈ body)

/-- `_raise_for_per_minute_limit`: a 413 whose body's `code` or `type` is
`rate_limit_exceeded` (#43). -/
@[py_mirror "logic.inference.openai_compatible._raise_for_per_minute_limit"
  "logic.inference.openai_compatible._error_fields"]
def perMinute (code : Nat) (body : List String) : Bool :=
  code == 413 && body.contains "rate_limit_exceeded"

/-- OpenAI-compatible: only a refused request (400/413) can be a context overflow, and a 413
marked as a rate limit is a per-minute limit first (#43). -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._raise_for_http_error"]
def classifyOpenAI (code : Nat) (body : List String) : Classified :=
  if code ∉ contextCodes then .other
  else if perMinute code body then .perMinuteLimit
  else if contains body ["context", "token", "length", "exceed", "maximum"] then
    .contextOverflow
  else .other

/-- `raise_for_unparsed_tool_call`: a runtime's parser refusing the call the model wrote, read
from its words. One list for both clients (DR-039, amended 2026-12-17); "in call to tool" is how
Ollama words it for Gemma 4. -/
@[py_mirror "logic.inference.openai_compatible.raise_for_unparsed_tool_call"]
def unparsedToolCall (body : List String) : Bool :=
  contains body ["xml syntax error", "tool call", "parsing tool", "parse tool", "in call to tool"]

/-- `_raise_for_http_error` before #43: a 413 rate limit holding "token" was an overflow. -/
def classifyOpenAIBefore (code : Nat) (body : List String) : Classified :=
  if code ∉ contextCodes then .other
  else if contains body ["context", "token", "length", "exceed", "maximum"] then
    .contextOverflow
  else .other

/-- Ollama's override: tool-call hints first, at any status (DR-039); then, only for a refused
request (`_CONTEXT_ERROR_CODES`), the context hints (`"context", "num_ctx", "too long",
"exceed"`) (#13). -/
@[py_mirror "logic.inference.ollama_chat.OllamaChatModel._raise_for_http_error"
  "logic.inference.ollama_chat._raise_for_error_text"]
def classifyOllama (code : Nat) (body : List String) : Classified :=
  if unparsedToolCall body then
    .malformedToolCall
  else if perMinute code body then .perMinuteLimit
  else if code ∈ contextCodes ∧ contains body ["context", "num_ctx", "too long", "exceed"] then
    .contextOverflow
  else .other

/-- An error Ollama sends inside a stream (`_NativeAccumulator.absorb` →
`_raise_for_error_text(text, in_stream=True)`): no status, so the words decide. Tool-call hints
first, then "rate limit" (retried like a 429, #43), then the context hints. -/
@[py_mirror "logic.inference.ollama_chat._NativeAccumulator.absorb"]
def classifyInStream (body : List String) : Classified :=
  if unparsedToolCall body then
    .malformedToolCall
  else if body.contains "rate limit" then .rateLimited
  else if contains body ["context", "num_ctx", "too long", "exceed"] then .contextOverflow
  else .other

/-- The in-stream reading before #43: the refusal branch of `classifyOllama`, with no 413 rule. -/
def classifyInStreamBefore (body : List String) : Classified :=
  if unparsedToolCall body then
    .malformedToolCall
  else if contains body ["context", "num_ctx", "too long", "exceed"] then .contextOverflow
  else .other

/-- DR-079 holds for the OpenAI-compatible client: a 429 is never a context overflow. -/
theorem openai_429_not_overflow (body : List String) : classifyOpenAI 429 body ≠ .contextOverflow := by
  simp [classifyOpenAI, contextCodes]

/-- Before #43, a 413 "tokens per minute" rate limit (Groq's wording) read as an overflow. -/
theorem openai_tpm_413_was_overflow :
    classifyOpenAIBefore 413 ["token", "exceed", "rate_limit_exceeded"] = .contextOverflow := by
  decide

/-- DR-079 (amended for #43): "A 413 whose body's `code` or `type` is `rate_limit_exceeded` is a
per-minute limit, not a context overflow (in Ollama's client, a tool-call parse error is still read
first, at any status, as DR-039 says)". On the OpenAI-compatible client whatever else the body
holds; on Ollama's, unless the body names a tool-call parse error. -/
@[dr_claim "DR-079.c10"]
theorem tpm_413_is_per_minute (body : List String) (h : body.contains "rate_limit_exceeded") :
    classifyOpenAI 413 body = .perMinuteLimit ∧
    (unparsedToolCall body = false →
      classifyOllama 413 body = .perMinuteLimit) := by
  have hm : "rate_limit_exceeded" ∈ body := by simpa using h
  refine ⟨by simp [classifyOpenAI, contextCodes, perMinute, hm], fun ht => ?_⟩
  simp [classifyOllama, ht, perMinute, hm]

/-- An error Ollama sends inside a stream whose text holds "rate limit" is classified
`.rateLimited` (the stream's fallback that retries it, DR-079.c11, is not modelled: Ollama's
NDJSON stream is outside the network model), unless it names a tool-call parse error. One without
it, such as "context length exceeded", is read as before (`in_stream_otherwise_unchanged`). -/
theorem in_stream_rate_limit_retried (body : List String) (h : body.contains "rate limit")
    (ht : unparsedToolCall body = false) :
    classifyInStream body = .rateLimited := by
  have hm : "rate limit" ∈ body := by simpa using h
  simp [classifyInStream, ht, hm]

/-- DR-079 (amended for #43): an in-stream error whose text holds "rate limit": "Such an error is
never read as a context overflow." Whatever else it holds: it is `.rateLimited`, or, if it names a
tool-call parse error, `.malformedToolCall`. -/
@[dr_claim "DR-079.c12"]
theorem in_stream_rate_limit_never_overflow (body : List String) (h : body.contains "rate limit") :
    classifyInStream body ≠ .contextOverflow := by
  have hm : "rate limit" ∈ body := by simpa using h
  unfold classifyInStream; split <;> simp_all

/-- The rule for the in-stream text leaves every body without "rate limit" as it was. -/
theorem in_stream_otherwise_unchanged (body : List String) (h : body.contains "rate limit" = false) :
    classifyInStream body = classifyInStreamBefore body := by
  unfold classifyInStream classifyInStreamBefore; split <;> simp_all

/-- DR-079 for both clients, the OpenAI-compatible one and Ollama's (which `ollama` and
`ollama-cloud` use): a rate limit, an authentication failure or a server error is never a context
overflow, whatever its body says. (Before #13, Ollama read a 429 "rate limit exceeded" as one.) -/
@[dr_claim "DR-079.c1"]
theorem rate_limit_auth_server_never_overflow (code : Nat) (body : List String)
    (h : code = 429 ∨ code = 401 ∨ code = 403 ∨ (500 ≤ code ∧ code < 600)) :
    classifyOpenAI code body ≠ .contextOverflow ∧ classifyOllama code body ≠ .contextOverflow := by
  have hc : code ∉ contextCodes := by simp [contextCodes]; omega
  have hp : perMinute code body = false := by simp [perMinute]; omega
  constructor
  · simp [classifyOpenAI, hc]
  · unfold classifyOllama; split <;> simp_all

/-- Ollama reads its context hints only on a refused request (#13). -/
@[dr_claim "DR-079.c8"]
theorem ollama_overflow_only_on_refusal (code : Nat) (body : List String)
    (h : classifyOllama code body = .contextOverflow) : code ∈ contextCodes := by
  unfold classifyOllama at h; split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hc; exact hc.1
      · cases h

/-- A refused request whose body names the context is still an overflow on Ollama. -/
theorem ollama_refusal_still_overflow :
    classifyOllama 400 ["exceed"] = .contextOverflow ∧
    classifyOllama 429 ["exceed"] = .other ∧
    classifyOllama 500 ["tool call"] = .malformedToolCall := by decide

/-- DR-039 (amended): both clients read a runtime's parse error the same way, at any status and
inside a stream, Gemma's wording included, and never as a rate limit or a context overflow. -/
@[dr_claim "DR-039.c15"]
theorem unparsed_call_read_alike (code : Nat) (body : List String) :
    (unparsedToolCall body = true →
      classifyOllama code body = .malformedToolCall ∧ classifyInStream body = .malformedToolCall) ∧
    unparsedToolCall ["in call to tool"] = true := by
  refine ⟨fun h => ⟨by simp [classifyOllama, h], by simp [classifyInStream, h]⟩, by decide⟩

end AutoSE.Retry
