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

## Providers-3: a 413 "tokens per minute" rate limit is read as a context overflow, #43 (fixed)

- Fixed by the PR for #43, as decided in #173 (option A): a 413 whose body's `code` or `type` is `rate_limit_exceeded` raises `ProviderRateLimitError` (`_raise_for_per_minute_limit`, read before the context hints, in both clients), which names the per-minute limit and says to send less or raise it, and is not retried. Ollama's in-stream `{"error": "rate limit exceeded"}` (a comment on #43) is retried like a 429 (`_RateLimitedInStream`, the stream falls back to the retried non-streaming request). DR-079 is amended (c10, c11). The refutation is now the proof `rate_limit_never_overflow` (DR-079.c7); the old witness is kept untagged as `tpm_rate_limit_read_as_overflow_before`, over `classifyOpenAIBefore`. `AutoSE.Decisions.D173.current_code_meets_A` shows the new classifiers meet the option chosen. The test is kept as a regression test.

- Claim (added): DR-079.c7: "A Rate Limit Is Never Read as a Context Overflow" (the DR's title).
- Code: `src/logic/inference/openai_compatible.py:422-430`. 413 is one of `_CONTEXT_ERROR_CODES`, and Groq answers a request over its tokens-per-minute budget with 413 and a body naming "tokens per minute (TPM)" and `"code": "rate_limit_exceeded"`. "token" is a context hint.
- Trigger: a Groq-hosted model on a free tier, with a request bigger than the per-minute budget.
- Repro: `_raise_for_http_error(HTTPError(..., 413, ..., body))` with Groq's body raises `ProviderContextLengthError`, on both `complete` and `stream` (`('logic.errors.ProviderContextLengthError', 1)`).
- Lean (before the fix): `AutoSE.Providers.Network.tpm_rate_limit_read_as_overflow_before` (and `AutoSE.Retry.openai_tpm_413_was_overflow` for the classifier alone).
- Test: `test_tpm_rate_limit_is_not_an_overflow`.
- Severity: low. A request over the per-minute budget can never succeed as sent, so reading it as an overflow (which makes the stage compact or end) is arguably the useful outcome, but it contradicts the DR's title and the run ends with a misleading "context window" message.
- security: no
- Fix: either check the body's `code`/`type` for `rate_limit_exceeded`/`tokens` before the hints and raise a distinct error naming the provider's per-minute limit, or narrow the DR's title to statuses other than 413.

## Providers-5: the session summariser's prompt cannot be replaced, #44 (fixed)

- Fixed by the PR for #30, #44 and #45: the prompt is named `session_summary`, is in `KNOWN_PROMPT_NAMES`, and `_compress_history` sends `format_prompt(resolve_prompt("session_summary", _SUMMARY_PROMPT, …), history=…)`. The refutation is now the proof `every_prompt_has_a_name` (DR-021.c1); the old witness is kept untagged as `summary_prompt_has_no_name_before`, over `promptSitesBefore`.

- Claim: DR-021.c1: "Every prompt gains a name and can be replaced via a `prompts:` mapping, resolved through `logic.prompt_overrides.resolve_prompt()`."
- Code: `src/logic/session.py:97` (`_SUMMARY_PROMPT`) is sent at `:1566` with `.format(history=…)`, without `resolve_prompt`; it has no entry in `KNOWN_PROMPT_NAMES` (`src/logic/prompt_overrides.py`). Every other module-level prompt is named.
- Trigger: a `prompts:` entry meant for the summary (any name) is ignored with an "is not a known prompt name" warning.
- Repro: `"summary" in KNOWN_PROMPT_NAMES` (or any name) is `False`; `grep resolve_prompt src/logic/session.py` finds nothing.
- Lean (before the fix): `AutoSE.Providers.Config.summary_prompt_has_no_name_before`, over the fact table `promptSitesBefore` (the old `promptSites`), which `test_providers_prompt_sites` recomputes from the source.
- Test: `test_every_prompt_has_a_name`.
- Severity: low. A repo cannot tune the one prompt that decides what a long session remembers, for a small model that needs different wording.
- security: no
- Fix: name it (`session_summary`), add it to `KNOWN_PROMPT_NAMES`, and send `format_prompt(resolve_prompt("session_summary", _SUMMARY_PROMPT, overrides), history=…)`.

## Providers-6: a badly typed `tuning:` override is accepted, #45 (fixed)

- Fixed by the PR for #30, #44 and #45: `_merged` converts each value with `_typed`, which refuses a `bool` for a number, a non-whole float for a count, and anything but text for a text field (YAML's empty value is `""`, which turns the field off). A number written as text still converts. The refutation is now the proof `badly_typed_override_refused` (DR-021.c6); the old witness is kept untagged as `badly_typed_override_accepted_before`, over `mergedBefore`.

- Claim: DR-021.c6: "a badly-typed override fails with a `ConfigurationError` naming the section and key"
- Code: `src/logic/tuning.py:233-236`: `value if isinstance(value, type(current)) else type(current)(value)`. `bool` is a subclass of `int`, so `True` is kept as is for an int field; `int(2.7)` truncates; `str(...)` accepts any value for a string field.
- Trigger: `craft: {max_tool_rounds: yes}` (YAML's `yes` is `True`, so one tool round), `max_tool_rounds: 2.7` (two), `classifier: {reasoning_effort: [low]}` (sent as `"['low']"`). Also `reasoning_effort:` left empty is `None` and becomes the string `"None"`, although the example config says "empty disables the field entirely".
- Repro: `Tuning.from_mapping({"craft": {"max_tool_rounds": True}}).craft.max_tool_rounds` is `True`; with `2.7` it is `2`; `Tuning.from_mapping({"classifier": {"reasoning_effort": ["low"]}}).classifier.reasoning_effort` is `"['low']"`. None raises.
- Lean (before the fix): `AutoSE.Providers.Config.badly_typed_override_accepted_before`.
- Test: `test_badly_typed_override_is_refused`.
- Severity: low. A typo-level mistake silently changes a bound or the field sent to the provider instead of being reported.
- security: no
- Fix: refuse `bool` for numeric fields, refuse a non-integral float for an int field, and accept only `str` (or `None` meaning empty) for a string field.

## Providers-101: a key with a Unicode space or C1 control character is accepted, #46 (fixed)

- Fixed by the PR for #46–#49: `validate_api_key` refuses `char.isspace() or unicodedata.category(char) == "Cc"`, so every Unicode space and every control character (C0, DEL, C1). The refutation is now the proof `validated_key_is_well_formed` (DR-036.c2); the old witness is kept untagged as `nonascii_space_key_accepted_before`, over `validateApiKeyBefore`. The test is kept as a regression test. Not covered, and not asked by DR-036: a format character such as U+200B (zero-width space) or a character outside latin-1 is still accepted.

- Claim: DR-036.c2: "A key must be non-empty, at most 4,096 characters, and contain no whitespace or control character"
- Code: `src/logic/credentials.py:87`. The check is `ord(char) < 0x21 or ord(char) == 0x7F`, which is ASCII only.
- Trigger: `validate_api_key("abc def")`, likewise `"abc\x85def"` (NEL: both whitespace and a C1 control) and `"abc def"`.
- Repro output: `'abc\xa0def' -> 'abc\xa0def'`, `'abc\x85def' -> 'abc\x85def'`, `'abc def' -> 'abc def'`, all accepted and stored.
- Lean (before the fix): `AutoSE.Providers.Credentials.nonascii_space_key_accepted_before`
- Test: `test_key_with_unicode_space_is_refused`
- Severity: low. `http.client` refuses CR/LF in header values, so this does not allow header injection. It does let a pasted key with a non-breaking space be stored; the key then fails at the provider, and a character outside latin-1 makes the request raise `UnicodeEncodeError` (a `ValueError`) while the header is encoded. That escapes the network-error classification in `_post_once`, which the Retry half of this cluster looks at.
- security: yes (secret and header handling)
- Fix: refuse `char.isspace() or unicodedata.category(char).startswith("C")`, or simply require `value.isascii() and value.isprintable() and " " not in value`.

## Providers-102: an empty `AUTOSE_API_KEY=` hides the stored key, #47 (fixed)

- Fixed by the PR for #46–#49: `_apply_environment` and `_with_stored_key` both read `_api_key_override()`, `AUTOSE_API_KEY` after `.strip()`, and an empty or blank value supplies no key. The refutation is now the proof `startup_key_follows_dr_order` (DR-036.c5), for every input; the old witness is kept untagged as `empty_autose_key_hides_stored_before`, over `startupKeyBefore`. `loadInference` (`Config.lean`) reads the variable the same way. The test is kept as a regression test.

- Claim: DR-036.c5: "Where a provider's key comes from, in order: `AUTOSE_API_KEY` (…); the credentials file; the provider's own conventional variable (…); a legacy `inference.api_key`."
- Code: `src/logic/config.py:165` (`if _ENV_API_KEY in os.environ: return config`) and `:329`. A variable that is set but empty counts as supplying a key.
- Trigger: `provider: ollama-cloud` in the config file, a key stored in Settings, and `AUTOSE_API_KEY=` exported empty (common in `.envrc` templates).
- Repro output: `AUTOSE_API_KEY='' with stored key: api_key ''`, against `has key True` without the variable. Start-up then refuses with "ollama-cloud needs an API key" although one is stored.
- Lean (before the fix): `AutoSE.Providers.Credentials.empty_autose_key_hides_stored_before`, over `startupKeyBefore`.
- Test: `test_empty_autose_api_key_does_not_hide_stored_key`
- Severity: low. It fails closed with a confusing message. It may be meant as an explicit "no key" override, but neither DR-036 nor the code says so.
- security: no (no key goes anywhere it should not)
- Fix: use `os.environ.get(_ENV_API_KEY)` truthiness in both places, as `_apply_environment` already does for the other variables, or document the empty override.

## Providers-106: the turn's "needs an API key" message is not the one a switch gives, #48 (fixed)

- Fixed by the PR for #46–#49: `connections.missing_key_message` builds the text, and both `provider_settings` and `_missing_key_warning` return it, so a start-up, a switch and a turn say the same words (the switch's, with no comma). The refutation is now the proof `turn_refusal_is_switch_refusal` (DR-058.c11); the old witness is kept untagged as `turn_message_differs_from_switch_before`, over `turnNeedsKeyBefore`. `no_key_refused_up_front` (DR-036.c8) states the one text for both. The test is kept as a regression test.

- Claim: DR-058.c11: "A session on a provider that needs a key, whose key was removed, refuses its next turn with the same "needs an API key" message a switch gives, rather than sending a request that fails with a 401."
- Code: `src/logic/session.py:1661` (`", or set "`) against `src/logic/connections.py:174` (`" or set "`).
- Repro output: switch: `ollama-cloud needs an API key. Add one in the dashboard's settings or set OLLAMA_API_KEY.` turn: `ollama-cloud needs an API key. Add one in the dashboard's settings, or set OLLAMA_API_KEY.`
- Lean (before the fix): `AutoSE.Providers.Session.turn_message_differs_from_switch_before`. The refusal itself holds (DR-058.c15, `removed_key_refuses_turn`, and `test_providers_stream_refuses_without_key` shows no request is sent).
- Test: `test_turn_refusal_says_what_a_switch_says`
- Severity: low. The text differs by a comma; the behaviour is right. A UI that matches the message would still break.
- security: no
- Fix: build both from one helper (`_missing_key_warning` for the registered provider) and raise it from `provider_settings`.

## Providers-107: removing a stored key that equals `AUTOSE_API_KEY` leaves no key, #49 (fixed)

- Fixed by the PR for #46–#49: `ProviderKey` takes `elsewhere=`, the key from outside the file, from whoever knows where its key came from. `load_config` records the provider that `AUTOSE_API_KEY` or a legacy `inference.api_key` was for (`AutoSEConfig.key_elsewhere_for`, a name) and the legacy key (`legacy_api_key`), and `config.key_from_elsewhere` gives the variable, else the legacy key, for that provider only. A dashboard reload keeps the start-up record: only the provider that had a key from elsewhere at start-up has one after a reload, and then with the legacy key as the file has it at the reload. `Session.from_setup`, `Session.use_provider` (back on the start-up provider), the dashboard's default holder and `SessionBridge.delete_key` pass it. A key that differs from what resolves still counts as from elsewhere, as before. The refutation is now the proof `removed_key_falls_back_to_elsewhere` (DR-058.c14): from any start-up (`startupKey`, `startupElsewhere`, `keyFromElsewhere`), once the stored key is removed the holder has `drOrder` without the file, and no other provider gets the key; `removed_key_falls_back_to_given` states it for any holder. The old witness is kept untagged as `removal_loses_env_key_before`, over `PK.initBefore`. The repro now builds the holder as a session does; `test_providers.py` and `test_gui_providers.py` cover a session, a switch back, a legacy key equal to or different from the stored one, the dashboard's default, a reload, and a default moved to another provider (no fallback there).

- Claim (added): DR-058.c14: "when the key was removed, to a key that came from elsewhere (`AUTOSE_API_KEY`, a legacy `inference.api_key`), else to none."
- Code: `src/logic/credentials.py:240`. `_elsewhere` is recorded only when the start-up key differs from what resolves. When `AUTOSE_API_KEY` holds the same key the user also saved, `_elsewhere` is empty, and `:252` falls back to nothing.
- Trigger: `AUTOSE_API_KEY=K`, and K also saved for `ollama-cloud` in Settings. The user deletes the saved key.
- Repro output: `changed True key now ''`. The next turn is refused with "needs an API key" while `AUTOSE_API_KEY` is still set.
- Lean (before the fix): `AutoSE.Providers.Session.removal_loses_env_key_before`
- Test: `test_removed_key_falls_back_to_startup_key`
- Severity: low. It fails closed, and only in that coincidence.
- security: no
- Fix: pass `ProviderKey` the start-up key's source explicitly (e.g. `elsewhere=` from `load_config`, set whenever `AUTOSE_API_KEY` or a legacy entry supplied it) rather than inferring it by comparison.

## Providers-103: comments in the user's `config.yaml` are kept, not lost (DR-036 is stale), #60 (fixed)

- **Fixed** (2026-12-12, #60): DR-036 amended per Discussion #140, so the record now says what the code does. DR-036.c14 is restated and proved by `AutoSE.Providers.Credentials.comments_kept_unless_rewritten`; the old witness is kept untagged as `comments_are_kept_before`, and the repro is an ordinary test.

- Claim: DR-036.c14: "The round trip is `yaml.safe_load`/`safe_dump`, so **comments in that file are lost**. It writes only the user file, never a repository's committed `.autose/config.yaml`."
- Code: `src/logic/user_config.py:165`. Since DR-059, `update_yaml_scalars` edits lines in place and keeps comments whenever the result parses to the expected document.
- Repro output: after `save_default_inference("vllm", "m", "http://h:8000/v1", path=p)` the file still begins `# my notes`.
- Lean: `AutoSE.Providers.Credentials.comments_are_kept`. The second sentence is registered as DR-036.c17 and proved (`default_goes_to_user_file`).
- Test: `test_default_round_trip_loses_comments`. It asserts the DR's sentence and so fails today. The fix is to the DR, after which this test and the claim should be retired, not the code changed.
- Severity: low. The documentation is out of date, and the behaviour is better than the DR says.
- security: no
- Fix: amend DR-036 to point at DR-059 (comments kept, with a full rewrite only for files the line editor will not vouch for).

## Providers-108: `inference.stream: false` does nothing on Ollama, #109 (fixed)

- Fixed by the PR for #23, #24 and #109: `OllamaChatModel.stream` reads the setting and, when it is off, hands the round to the parent's `stream`, which sends one `complete()` (`"stream": false` on `/api/chat`). The refutation is now the proof `stream_false_is_plain` (CODE.stream-false, every provider); the old witness is kept untagged as `ollama_ignores_stream_false_before`. The test is kept as a regression test.

- Claim (added): CODE.stream-false, the `InferenceSettings.stream` docstring: "``False`` sends each round as one non-streaming request." No Decision Record covers `inference.stream`; it came with `03c318b` (a port from AutoSE Pro).
- Code: `src/logic/inference/ollama_chat.py:101`. `OllamaChatModel.stream` overrides the OpenAI-compatible `stream`, which checks `self._settings.stream`, and always builds its body with `stream=True`. Nothing else sets the field: only `inference.stream` in a config file (`config.py:261`); no tier or CLI flag.
- Trigger: `inference: {stream: false}` with provider `ollama` (the default) or `ollama-cloud`.
- Repro output: the `stream` field each client sends with `stream=False`: vllm `None` (one plain request), ollama `True`.
- Lean (before the fix): `AutoSE.Providers.StreamSetting.ollama_ignores_stream_false_before`
- Test: `test_stream_false_sends_one_non_streaming_request`
- Severity: low. A user who set it to get past a buffering proxy still gets a streamed reply.
- security: no
- Fix: in `OllamaChatModel.stream`, when the setting is off, call `complete()` and yield its chunks, as the parent class does.

## Providers-109: a key that cannot be a header is accepted, #156 (fixed)

- Fixed by the PR for #156–#158: `validate_api_key` also refuses any character above U+00FF, so every key it accepts can be encoded in `Authorization: Bearer <key>`, and `load_config` checks `AUTOSE_API_KEY`, and a legacy `inference.api_key` when it is the key in use, the same way (a `ConfigurationError` that names the variable or the setting, never the key). A legacy key that is not in use is not checked at start-up, and is no fallback for a removed saved key if it could not be sent. The refutation is now the proof `validated_key_is_header_encodable` (CODE.key-header); the old witness is kept untagged as `key_that_cannot_be_a_header_accepted_before`, over `validateApiKeyBeforeHeader`. The test is kept as a regression test. Latin-1 letters (U+00A0–U+00FF that are not spaces or controls, such as `é`) are still accepted, since a header can carry them; a format character inside Latin-1 (U+00AD, a soft hyphen) is too. `OLLAMA_API_KEY` and a hand-edited credentials file are checked when read since the PR for #30, #44 and #45: `CredentialStore.resolve` refuses either, naming the variable or the file.

Seen while checking #46's fix (the PR for #46–#49), which still accepts these keys.

- Claim (added): CODE.key-header, the `validate_api_key` docstring: "Return *key* stripped, or refuse a value that cannot be a header." DR-036.c2 ("no whitespace or control character") does not rule these keys out: a format character (`Cf`, such as U+200B) or a letter outside Latin-1 is neither. That is a gap in the DR.
- Code: `src/logic/credentials.py:87` refuses only `ord < 0x21` or DEL; the PR for #46 refuses `isspace()` or category `Cc`. Both accept a zero-width space, a word joiner (U+2060), a BOM (U+FEFF) and a Cyrillic letter. `http.client.putheader` encodes the value as Latin-1, so every request with the key (`openai_compatible.py:383`, `catalog.py:171`) raises `UnicodeEncodeError`, a `ValueError` that `_post_once` does not catch (it catches `HTTPError`, `OSError`, `HTTPException`, `JSONDecodeError`). `AUTOSE_API_KEY` (`config.py:329`), `OLLAMA_API_KEY` and a legacy `inference.api_key` are not validated at all.
- Trigger: a key pasted with a zero-width space (from a web page or a chat message), saved in the dashboard, or set in `AUTOSE_API_KEY`.
- Repro: `validate_api_key("sk-test-000\u200b")` returns the key. In the dashboard the vLLM card then says "not running here" (its probe fails with "unexpected probe failure: 'latin-1' codec can't encode character '\u200b' …") and the next run stops with the same text; `--json` ends with an `error` line of kind `UnicodeEncodeError` and a traceback. The key never leaves the machine: the header is encoded before the connection opens.
- Lean (before the fix): `AutoSE.Providers.Credentials.key_that_cannot_be_a_header_accepted_before` (also shows the key is well formed by DR-036.c2's words)
- Test: `test_a_key_that_cannot_be_a_header_is_refused`
- Severity: low. A run fails with a message that does not name the key; nothing is sent anywhere.
- security: no (no key is sent, written or shown; `http.client` still refuses CR/LF)
- Fix: refuse a key that is not printable ASCII (`value.isascii() and value.isprintable() and " " not in value`), apply the same check to `AUTOSE_API_KEY` and the other sources, and say in DR-036 which characters a key may hold.

## Observations (not tied to a claim)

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
