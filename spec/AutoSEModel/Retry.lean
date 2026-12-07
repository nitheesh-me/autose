/-
Classifying a provider's HTTP error (DR-079): `OpenAICompatibleChatModel._raise_for_http_error`
(`src/logic/inference/openai_compatible.py`) and its override in `OllamaChatModel`
(`src/logic/inference/ollama_chat.py`), which the `ollama` and `ollama-cloud` providers use.

A body is modelled as the list of hint substrings it contains (the code tests
`hint in body.lower()`, so "exceeded" contains the hint "exceed").
-/
import AutoSEModel.Trace

namespace AutoSE.Retry

inductive Classified where
  | contextOverflow      -- `ProviderContextLengthError`: ends the stage
  | malformedToolCall    -- `MalformedToolCallError`: retried in the call (DR-039)
  | other                -- plain `InferenceError`
  deriving DecidableEq, Repr

/-- `_CONTEXT_ERROR_CODES` of the OpenAI-compatible client. -/
def contextCodes : List Nat := [400, 413, 422]

def contains (body : List String) (hints : List String) : Bool := hints.any (· ∈ body)

/-- OpenAI-compatible: only a refused request (400/413) can be a context overflow. -/
@[py_mirror "logic.inference.openai_compatible.OpenAICompatibleChatModel._raise_for_http_error"]
def classifyOpenAI (code : Nat) (body : List String) : Classified :=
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
  if contains body ["xml syntax error", "tool call", "parsing tool", "parse tool"] then
    .malformedToolCall
  else if code ∈ contextCodes ∧ contains body ["context", "num_ctx", "too long", "exceed"] then
    .contextOverflow
  else .other

/-- DR-079 holds for the OpenAI-compatible client: a 429 is never a context overflow. -/
theorem openai_429_not_overflow (body : List String) : classifyOpenAI 429 body ≠ .contextOverflow := by
  simp [classifyOpenAI, contextCodes]

/-- A 413 "tokens per minute" rate limit (Groq's wording) still reads as an overflow. -/
theorem openai_tpm_413_is_overflow : classifyOpenAI 413 ["token"] = .contextOverflow := by decide

/-- DR-079 for both clients, the OpenAI-compatible one and Ollama's (which `ollama` and
`ollama-cloud` use): a rate limit, an authentication failure or a server error is never a context
overflow, whatever its body says. (Before #13, Ollama read a 429 "rate limit exceeded" as one.) -/
@[dr_claim "DR-079.c1"]
theorem rate_limit_auth_server_never_overflow (code : Nat) (body : List String)
    (h : code = 429 ∨ code = 401 ∨ code = 403 ∨ (500 ≤ code ∧ code < 600)) :
    classifyOpenAI code body ≠ .contextOverflow ∧ classifyOllama code body ≠ .contextOverflow := by
  have hc : code ∉ contextCodes := by simp [contextCodes]; omega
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
    · rename_i hc; exact hc.1
    · cases h

/-- A refused request whose body names the context is still an overflow on Ollama. -/
theorem ollama_refusal_still_overflow :
    classifyOllama 400 ["exceed"] = .contextOverflow ∧
    classifyOllama 429 ["exceed"] = .other ∧
    classifyOllama 500 ["tool call"] = .malformedToolCall := by decide

end AutoSE.Retry
