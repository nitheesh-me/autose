/-
DR-079: A Rate Limit Is Never Read as a Context Overflow.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-079.toml`, with their reasons:
* DR-079.c6: A statement about which files a change touched, not about behaviour.
-/
import AutoSEModel.Providers.Network
import AutoSEModel.Providers.OllamaStream
import AutoSEModel.Retry

namespace AutoSE.DR.DR_079

/-- "A rate limit (429), an authentication failure (401, 403) or a server error (5xx) is never one, whatever its message says." (DR-079.c1) -/
def c1 : Prop := type_of% @AutoSE.Retry.rate_limit_auth_server_never_overflow

/-- "`_raise_for_http_error` returns at once unless the status is 400, 413 or 422 (`_CONTEXT_ERROR_CODES`). Only then are the hint words looked for." (DR-079.c2) -/
def c2 : Prop := type_of% @AutoSE.Providers.Network.only_refusals_are_read

/-- "The `HTTPError` branch of `stream` skips the translation for a transient status (429, 502, 503, 504) and goes straight to the non-streaming fallback, which retries it with the existing backoff, as `complete` already did." (DR-079.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Network.stream_transient_status_falls_back

/-- "A real overflow under 400, 413 or 422 is still a `ProviderContextLengthError`, on the streaming path too." (DR-079.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Network.real_overflow_still_typed

/-- "A server that reports a context overflow under some other status (a 500, say) now gets a generic `InferenceError` instead of the typed one." (DR-079.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Network.other_status_is_generic

/-- "A Rate Limit Is Never Read as a Context Overflow" (DR-079.c7) -/
def c7 : Prop := type_of% @AutoSE.Providers.Network.rate_limit_never_overflow

/-- "It reads its context hints only on a refused request (400, 413, 422)." (DR-079.c8) -/
def c8 : Prop := type_of% @AutoSE.Retry.ollama_overflow_only_on_refusal

/-- "Its `stream` handles a failure as the OpenAI-compatible `stream` does: a transient status, a dropped connection or an HTTP protocol error falls back to the retried non-streaming request, and any other network error ends the run with `InferenceTimeoutError`." (DR-079.c9) -/
def c9 : Prop := type_of% @AutoSE.Providers.OllamaStream.stream_failures_as_openai

/-- "A 413 whose body's `code` or `type` is `rate_limit_exceeded` is a per-minute limit, not a context overflow (in Ollama's client, a tool-call parse error is still read first, at any status, as DR-039 says)" (DR-079.c10) -/
def c10 : Prop := type_of% @AutoSE.Retry.tpm_413_is_per_minute

/-- "An error Ollama sends inside a stream whose text holds "rate limit" is retried like a 429" (DR-079.c11) -/
def c11 : Prop := type_of% @AutoSE.Providers.OllamaStream.in_stream_rate_limit_like_429

/-- "Such an error is never read as a context overflow." (DR-079.c12) -/
def c12 : Prop := type_of% @AutoSE.Retry.in_stream_rate_limit_never_overflow

/-- DR-079 decides: a rate limit is never read as a context overflow: context hints are read only
for a refused request (400, 413, 422), so a 429, 401, 403 or 5xx never is, and a 413 saying
`rate_limit_exceeded` is a rate limit; an overflow under 400, 413 or 422 is still typed, one under
another status a generic error; a transient status while streaming goes straight to the retried
non-streaming fallback; and Ollama's client follows the same rule, retrying a streamed "rate
limit" error like a 429 and never reading it as an overflow. -/
def spec : Prop := (c7 ∧ c1 ∧ c2 ∧ c10 ∧ c4 ∧ c5) ∧ c3 ∧ (c8 ∧ c9 ∧ c11 ∧ c12)

/-- **DR-079**, the headline. -/
@[dr_claim "DR-079"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Providers.Network.rate_limit_never_overflow, @AutoSE.Retry.rate_limit_auth_server_never_overflow, @AutoSE.Providers.Network.only_refusals_are_read, @AutoSE.Retry.tpm_413_is_per_minute, @AutoSE.Providers.Network.real_overflow_still_typed, @AutoSE.Providers.Network.other_status_is_generic⟩, @AutoSE.Providers.Network.stream_transient_status_falls_back, ⟨@AutoSE.Retry.ollama_overflow_only_on_refusal, @AutoSE.Providers.OllamaStream.stream_failures_as_openai, @AutoSE.Providers.OllamaStream.in_stream_rate_limit_like_429, @AutoSE.Retry.in_stream_rate_limit_never_overflow⟩⟩

end AutoSE.DR.DR_079

