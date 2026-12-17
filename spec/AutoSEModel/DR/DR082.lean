/-
DR-082: A Broken Pipe Is Retried, So Is the Machine's Network Changing Once the Host Has Answered, and No Network Error Escapes as a Crash.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Providers.Network

namespace AutoSE.DR.DR_082

/-- "`_is_connection_failure` now matches any `ConnectionError` (refused, reset, aborted and broken pipe, which is the whole family) instead of naming three of them, with "broken pipe" added to its text fallback. It is retried with the same backoff as a reset." (DR-082.c1) -/
def c1 : Prop := type_of% @AutoSE.Providers.Network.any_connection_error_is_transient

/-- "`_NETWORK_CHANGED_ERRNOS` holds `EADDRNOTAVAIL`, `ENETDOWN`, `ENETRESET` and `EHOSTDOWN`, the errors that say this machine's own network changed rather than that the endpoint refused. `_is_network_change` recognises them raw or as a `URLError`'s reason." (DR-082.c2) -/
def c2 : Prop := type_of% @AutoSE.Providers.Network.network_change_errnos

/-- "`_is_transient` treats them exactly as DR-078 treats a lost name lookup: retried after the endpoint has answered at least once (`_reached`), raised at once before that, when a wrong address is the likelier cause." (DR-082.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Network.network_change_like_name_lookup

/-- "`stream` and `_post_once` now catch any `OSError` (of which `URLError`, `TimeoutError`, `ConnectionError` and `ssl.SSLError` are all kinds) and send it through the same classification." (DR-082.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Network.any_oserror_is_classified

/-- "What is transient is retried; anything else becomes `InferenceTimeoutError` with the usual "could not reach the inference backend" message." (DR-082.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Network.oserror_retried_or_timeout

/-- "The run then ends the way any failed run ends: an `error` line, the turn's `finally` stopping what it started, a non-zero exit." (DR-082.c6) -/
def c6 : Prop := type_of% @AutoSE.Providers.Network.failed_run_ends_cleanly

/-- "the backoff (`_TRANSIENT_RETRY_DELAYS`) and the rule that a read timeout is not retried are unchanged." (DR-082.c7) -/
def c7 : Prop := type_of% @AutoSE.Providers.Network.backoff_unchanged_and_timeout_not_retried

/-- "No network error escapes as a crash." (DR-082.c8) -/
def c8 : Prop := type_of% @AutoSE.Providers.Network.no_network_error_escapes

/-- "A body cut short (`IncompleteRead`: the server closed the connection before sending all it announced) is a dropped connection and is retried like a reset. Any other, such as a `BadStatusLine`, becomes `InferenceTimeoutError`." (DR-082.c9) -/
def c9 : Prop := type_of% @AutoSE.Providers.Network.protocol_errors_classified

/-- "A stream that meets a protocol error of either kind still falls back to the retried non-streaming request, as it did before, so a one-off protocol error does not end the run." (DR-082.c10) -/
def c10 : Prop := type_of% @AutoSE.Providers.Network.stream_protocol_error_falls_back

/-- DR-082 decides: every connection error, a network change once the host has answered, a broken
pipe and a body cut short are retried with the unchanged backoff; anything else becomes the usual
"could not reach" error and the run ends as a failed run does, so no network error escapes as a
crash, and a stream that fails falls back to the retried plain request. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10

/-- **DR-082**, the headline. -/
@[dr_claim "DR-082"]
theorem holds : spec :=
  ⟨@AutoSE.Providers.Network.any_connection_error_is_transient, @AutoSE.Providers.Network.network_change_errnos, @AutoSE.Providers.Network.network_change_like_name_lookup, @AutoSE.Providers.Network.any_oserror_is_classified, @AutoSE.Providers.Network.oserror_retried_or_timeout, @AutoSE.Providers.Network.failed_run_ends_cleanly, @AutoSE.Providers.Network.backoff_unchanged_and_timeout_not_retried, @AutoSE.Providers.Network.no_network_error_escapes, @AutoSE.Providers.Network.protocol_errors_classified, @AutoSE.Providers.Network.stream_protocol_error_falls_back⟩

end AutoSE.DR.DR_082

