/-
DR-078: A Dropped TLS Connection Is Retried, and So Is a Lost Name Lookup Once the Host Has Answered.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-078.toml`, with their reasons:
* DR-078.c7: A statement about which files a change touched, not about behaviour.
-/
import AutoSEModel.Providers.Network

namespace AutoSE.DR.DR_078

/-- "The backoff itself (`_TRANSIENT_RETRY_DELAYS`, about 15 minutes in all) and the rule that a read timeout is not retried are unchanged." (DR-078.c1) -/
def c1 : Prop := type_of% @AutoSE.Providers.Network.backoff_unchanged_and_timeout_not_retried

/-- "`ssl.SSLEOFError`, raw or as a `URLError`'s `.reason`, is matched by type in `_is_connection_failure`, with the message ("EOF occurred in violation of protocol") as a text fallback the way the existing checks have one." (DR-078.c2) -/
def c2 : Prop := type_of% @AutoSE.Providers.Network.ssl_eof_is_a_connection_failure

/-- "`stream` and `_post_once` now also catch `ssl.SSLError` and `ConnectionError`, so a drop while reading the body reaches the same classification instead of escaping unwrapped. A dropped stream then falls back to the retried non-streaming request, as a reset one already did." (DR-078.c3) -/
def c3 : Prop := type_of% @AutoSE.Providers.Network.dropped_tls_stream_falls_back

/-- "A certificate that fails verification (`ssl.SSLCertVerificationError`) is a configuration problem. Retrying it for 15 minutes would only hide it, so it raises `InferenceTimeoutError` on the first try, as before." (DR-078.c4) -/
def c4 : Prop := type_of% @AutoSE.Providers.Network.cert_failure_fails_at_once

/-- "After that, a host name that stops resolving is a network blip and is retried with the same backoff. Before that, it is most likely a typo in the configured address, and it fails at once." (DR-078.c5) -/
def c5 : Prop := type_of% @AutoSE.Providers.Network.name_lookup_retried_only_once_reached

/-- "`_is_transient` is the one place both paths ask "is this worth retrying?"." (DR-078.c6) -/
def c6 : Prop := type_of% @AutoSE.Providers.Network.one_place_decides

/-- DR-078 decides: a dropped TLS connection, raw or wrapped, and a lost name lookup once the host
has answered are retried with the unchanged backoff, through the one `_is_transient` both paths
ask; a failed certificate check and a name that never resolved fail at once. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6

/-- **DR-078**, the headline. -/
@[dr_claim "DR-078"]
theorem holds : spec :=
  ⟨@AutoSE.Providers.Network.backoff_unchanged_and_timeout_not_retried, @AutoSE.Providers.Network.ssl_eof_is_a_connection_failure, @AutoSE.Providers.Network.dropped_tls_stream_falls_back, @AutoSE.Providers.Network.cert_failure_fails_at_once, @AutoSE.Providers.Network.name_lookup_retried_only_once_reached, @AutoSE.Providers.Network.one_place_decides⟩

end AutoSE.DR.DR_078

