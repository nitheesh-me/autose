/-
Decision #173 (https://github.com/nitheesh-me/autose/discussions/173, from #43): what should a
rate limit that does not come as a 429 become?

Two cases reached the context-overflow path before #43, against DR-079's title (DR-079.c7, "A Rate
Limit Is Never Read as a Context Overflow"):

* Groq answers a request over its tokens-per-minute budget with HTTP 413 and a body holding
  "tokens per minute (TPM)" and `"code": "rate_limit_exceeded"`. 413 is a refusal status
  (`_CONTEXT_ERROR_CODES`) and "token" is a context hint (`AutoSE.Retry.classifyOpenAI`).
* Ollama sends an error inside a stream as an NDJSON line `{"error": "rate limit exceeded"}`
  after a 200, with no status. `_NativeAccumulator.absorb` reads it with
  `_raise_for_error_text(text)`, whose `context` flag is true there, and "exceeded" holds the
  hint "exceed" (`AutoSE.Retry.classifyOllama` on a refusal status).

A body is the list of substrings it holds, as in `AutoSE.Retry`. The options are stated over an
HTTP classifier `H` (status, body) and an in-stream classifier `S` (body), each giving what the
run does next.

Decided: A (2026-12-12). The PR for #43 implements it; `current_code_meets_A` shows the new
classifiers meet it, and `before_code_meets_none` keeps what the code did before.

Writing them down showed that the code before #43 met none of the three, that B cannot keep DR-079's
title as written, and that every option's in-stream half needs a rule that reads more words than
today's hints: "rate limit exceeded" and Ollama's own overflow text ("context length exceeded")
share the only hint either holds.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Retry

namespace AutoSE.Decisions.D173

open AutoSE.Retry

/-- What the run does with the error. -/
inductive Reading where
  | overflow    -- `ProviderContextLengthError`: the run ends as a context-window refusal
  | perMinute   -- a distinct error naming the provider's per-minute limit: the run ends with it
  | retried     -- waited on and retried, as a 429 is (about 15 minutes in all)
  | other       -- a generic `InferenceError`
  deriving DecidableEq, Repr

abbrev Body := List String
abbrev HttpFn := Nat → Body → Reading
abbrev StreamFn := Body → Reading

/-- Groq's 413 body for a request over its tokens-per-minute budget. -/
def groqTpm : Body := ["token", "tokens per minute", "rate_limit_exceeded"]

/-- Ollama's in-stream rate limit: `{"error": "rate limit exceeded"}`. -/
def ollamaRate : Body := ["exceed", "rate limit"]

/-- A real overflow over HTTP: vLLM's 400 "maximum context length is … tokens". -/
def httpOverflow : Body := ["context", "token", "length", "maximum"]

/-- A real overflow inside an Ollama stream: "context length exceeded". -/
def streamOverflow : Body := ["context", "exceed"]

def toReading : Classified → Reading
  | .contextOverflow => .overflow
  | .perMinuteLimit => .perMinute
  | .rateLimited => .retried
  | _ => .other

/-- `_raise_for_http_error` before #43 (OpenAI-compatible). -/
def beforeHttp : HttpFn := fun code b => toReading (classifyOpenAIBefore code b)

/-- `_raise_for_error_text(text)` inside a stream before #43: the refusal branch, with no rate-limit
rule. -/
def beforeStream : StreamFn := fun b => toReading (classifyInStreamBefore b)

/-- The classifiers since #43. -/
def nowHttp : HttpFn := fun code b => toReading (classifyOpenAI code b)
def nowStream : StreamFn := fun b => toReading (classifyInStream b)

/-- What every option keeps: a real overflow is still one, over HTTP and inside a stream. -/
def keepsOverflow (H : HttpFn) (S : StreamFn) : Prop :=
  H 400 httpOverflow = .overflow ∧ S streamOverflow = .overflow

/-- DR-079.c7 for these two inputs: neither rate limit is read as a context overflow. -/
def titleHolds (H : HttpFn) (S : StreamFn) : Prop :=
  H 413 groqTpm ≠ .overflow ∧ S ollamaRate ≠ .overflow

/-- Option A: the 413 becomes a distinct error naming the per-minute limit; the in-stream rate
limit is retried like a 429. -/
def optionA (H : HttpFn) (S : StreamFn) : Prop :=
  H 413 groqTpm = .perMinute ∧ S ollamaRate = .retried ∧ keepsOverflow H S

/-- Option B: the 413 stays an overflow as before #43, and DR-079's title is narrowed to say so; the
in-stream rate limit is retried. -/
def optionB (H : HttpFn) (S : StreamFn) : Prop :=
  H 413 groqTpm = .overflow ∧ S ollamaRate = .retried ∧ keepsOverflow H S

/-- Option C: the 413 is retried like a 429, and so is the in-stream rate limit. -/
def optionC (H : HttpFn) (S : StreamFn) : Prop :=
  H 413 groqTpm = .retried ∧ S ollamaRate = .retried ∧ keepsOverflow H S

/-- The code before #43 met none of the options: the in-stream rate limit was an overflow. -/
theorem before_code_meets_none :
    ¬ optionA beforeHttp beforeStream ∧ ¬ optionB beforeHttp beforeStream ∧
      ¬ optionC beforeHttp beforeStream := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have := h.1; revert this; decide
  · have := h.2.1; revert this; decide
  · have := h.1; revert this; decide

/-- …it did keep real overflows, and broke DR-079's title on both inputs. -/
theorem before_code_keeps_overflow_breaks_title :
    keepsOverflow beforeHttp beforeStream ∧
      beforeHttp 413 groqTpm = .overflow ∧ beforeStream ollamaRate = .overflow := by
  unfold keepsOverflow; decide

/-- The options are exclusive: they read the 413 three different ways. -/
theorem A_conflicts_B (H : HttpFn) (S : StreamFn) : optionA H S → optionB H S → False :=
  fun a b => by have := a.1.symm.trans b.1; cases this

theorem A_conflicts_C (H : HttpFn) (S : StreamFn) : optionA H S → optionC H S → False :=
  fun a c => by have := a.1.symm.trans c.1; cases this

theorem B_conflicts_C (H : HttpFn) (S : StreamFn) : optionB H S → optionC H S → False :=
  fun b c => by have := b.1.symm.trans c.1; cases this

/-- A and C keep DR-079's title; B cannot, so B means narrowing it. -/
theorem A_keeps_title (H : HttpFn) (S : StreamFn) (h : optionA H S) : titleHolds H S :=
  ⟨by rw [h.1]; decide, by rw [h.2.1]; decide⟩

theorem C_keeps_title (H : HttpFn) (S : StreamFn) (h : optionC H S) : titleHolds H S :=
  ⟨by rw [h.1]; decide, by rw [h.2.1]; decide⟩

theorem B_breaks_title (H : HttpFn) (S : StreamFn) (h : optionB H S) : ¬ titleHolds H S :=
  fun t => t.1 h.1

/-- A rule that decides an in-stream error by "exceed" alone. -/
def exceedOnly (S : StreamFn) : Prop :=
  ∀ b b', ("exceed" ∈ b ↔ "exceed" ∈ b') → S b = S b'

/-- The in-stream half of every option needs another word: Ollama's rate limit and its own
overflow text both hold "exceed", so a rule that decides by "exceed" alone cannot retry one and
keep the other an overflow. The words that tell them apart are "context" (only the overflow)
and "rate limit" (only the rate limit); there is no status to read instead. -/
theorem in_stream_needs_another_word (H : HttpFn) (S : StreamFn) (hs : exceedOnly S)
    (hr : S ollamaRate = .retried) (hk : keepsOverflow H S) : False := by
  have : S ollamaRate = S streamOverflow := hs _ _ (by decide)
  rw [hr, hk.2] at this; cases this

/-- …and the rule before #43 read every body with "exceed" and nothing else as an overflow,
which is what the in-stream rate limit was. -/
theorem before_exceed_is_overflow : beforeStream ["exceed"] = .overflow ∧
    beforeStream ollamaRate = .overflow := by decide

/-- The decision taken: the code since #43 meets option A, and so keeps DR-079's title. -/
theorem current_code_meets_A : optionA nowHttp nowStream ∧ titleHolds nowHttp nowStream := by
  have h : optionA nowHttp nowStream := by unfold optionA keepsOverflow; decide
  exact ⟨h, A_keeps_title _ _ h⟩

/-- Each option can be met (so the choice is not forced by the model): a classifier per option
that reads the body's `rate_limit_exceeded` code over HTTP and the words "rate limit" in a stream,
and is otherwise the code before #43. -/
def proposedHttp (onTpm : Reading) : HttpFn := fun code b =>
  if code = 413 ∧ "rate_limit_exceeded" ∈ b then onTpm else beforeHttp code b

def proposedStream : StreamFn := fun b =>
  if "rate limit" ∈ b then .retried else beforeStream b

theorem A_satisfiable : optionA (proposedHttp .perMinute) proposedStream := by
  unfold optionA keepsOverflow; decide
theorem B_satisfiable : optionB (proposedHttp .overflow) proposedStream := by
  unfold optionB keepsOverflow; decide
theorem C_satisfiable : optionC (proposedHttp .retried) proposedStream := by
  unfold optionC keepsOverflow; decide

end AutoSE.Decisions.D173
