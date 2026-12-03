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

/-- Ollama's override: every status, tool-call hints first, then context hints
(`"context", "num_ctx", "too long", "exceed"`). -/
@[py_mirror "logic.inference.ollama_chat.OllamaChatModel._raise_for_http_error"
  "logic.inference.ollama_chat._raise_for_error_text"]
def classifyOllama (_code : Nat) (body : List String) : Classified :=
  if contains body ["xml syntax error", "tool call", "parsing tool", "parse tool"] then
    .malformedToolCall
  else if contains body ["context", "num_ctx", "too long", "exceed"] then .contextOverflow
  else .other

/-- DR-079 holds for the OpenAI-compatible client: a 429 is never a context overflow. -/
theorem openai_429_not_overflow (body : List String) : classifyOpenAI 429 body ≠ .contextOverflow := by
  simp [classifyOpenAI, contextCodes]

/-- A 413 "tokens per minute" rate limit (Groq's wording) still reads as an overflow. -/
theorem openai_tpm_413_is_overflow : classifyOpenAI 413 ["token"] = .contextOverflow := by decide

/-- …but not for Ollama: a 429 or 503 "rate limit exceeded" is read as a context overflow and
ends the run. -/
@[dr_refutes "DR-079.c1" 13]
theorem ollama_rate_limit_is_overflow :
    classifyOllama 429 ["exceed"] = .contextOverflow ∧
    classifyOllama 503 ["exceed"] = .contextOverflow ∧
    classifyOpenAI 429 ["exceed"] = .other := by decide

end AutoSE.Retry
