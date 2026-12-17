# Context cluster: findings from the Lean model

DRs: DR-010, DR-022, DR-034, DR-035, DR-059. Model: `spec/AutoSEModel/Context/` (`Budget`,
`Advice`, `Window`, `Facts`, `Json`). Differential tests: `tests/model/test_differential_context.py`;
repros: `tests/model/test_findings_context.py`.

Result: 33 claims proved, 4 refuted (Context-1 and Context-5 since fixed), none newly out of scope (DR-034.c10 and DR-059.c8 were
already out of scope in the register and are unchanged).

## Context-1: a blocking verdict recommends the window already served, #29 (fixed)

- Fixed by #29's PR: the `blocking` target is `max(min_usable, min(comfortable, ceiling))`, and
  when the model's maximum is below `min_usable` there is no recommendation and no remedy; the
  detail, the terminal warning and the refusal say to pick a model with a larger window. DR-034 is
  amended (DR-034.c11, DR-034.c12). The refutation below is now the proof `remedy_never_current`
  (DR-034.c6), with `blocking_target_clears_floor` and `blocking_unreachable_no_remedy`; the old
  witness is kept untagged as `blocking_recommended_current_before_fix`, and the same input is
  `blocking_witness_after_fix`. The test is kept as a regression test.

- **Claim:** DR-034.c6, "The remedy is computed, and never the value already in use"
- **Code:** `src/logic/inference/context_advice.py:144` (`target = min(comfortable, ceiling)` in
  the `served < min_usable` branch)
- **Trigger:** a model whose published maximum is the window it is served at, below the minimum:
  `context_length = max_context_length = 4096`, `min_usable = 8192`. `ceiling` is the maximum,
  so the target is `min(32768, 4096) = 4096`, the served window.
- **Repro:**

  ```python
  from logic.inference.catalog import ModelInfo
  from logic.inference.context_advice import advise_context
  from logic.session import _capability_warnings
  i = ModelInfo("m", context_length=4096, max_context_length=4096, context_length_measured=True)
  a = advise_context(i, provider="ollama", min_usable=8192); print(a.level, a.recommended, repr(a.remedy))
  a = advise_context(i, provider="ollama", min_usable=8192, adjustable=True); print(a.level, a.recommended, repr(a.remedy))
  print(_capability_warnings(i, "vllm"))
  ```

  ```
  blocking 4096 'OLLAMA_CONTEXT_LENGTH=4096 ollama serve'
  blocking 4096 'inference:\n  context_limit: 4096'
  ('a 4,096-token window is below the 8,192 AutoSE needs to work usefully. ... Raise it: `vllm serve <model> --max-model-len 4096`.',)
  ```

  The terminal tells the user to "raise" the window to the size it already is; on Ollama
  (adjustable) the dashboard says "Raise it to 4,096 from the dashboard's CTX panel".
- **Lean:** was `AutoSE.Context.Advice.blocking_recommends_current` (`@[dr_refutes "DR-034.c6" 29]`); now the untagged `blocking_recommended_current_before_fix`
- **Severity:** low. The run is still refused correctly; the remedy is a no-op that sends the
  user to change a setting that cannot help, which is the failure DR-034 was written to stop.
- **Security:** no
- **Suggested fix:** in the blocking branch, when `min(comfortable, ceiling) <= served` (the model
  cannot go higher), return `recommended=None` and no remedy, and say "pick a model with a larger
  window". Related: the same target ignores `min_usable`, so with a tuned
  `min_usable_context_tokens` above 32k (say 65,536) and a 40,000-token window on a 262k model,
  `_require_usable_context` refuses the run and recommends 32,768: a decrease, below the floor
  it just refused on. `max(min_usable, min(comfortable, ceiling))` capped at the ceiling fixes both.

## Context-2: the window picker stops at 262,144, #30 (fixed)

- **Fixed by** the PR for #30, #44 and #45: `window_choices` offers every power of two
  (`_POWERS_OF_TWO`, 2^0 … 2^63) from the `min_usable` it is given to the model's maximum, and
  still stops at 131,072 when no maximum is published. The refutation is now the proof
  `choices_are_the_powers_of_two` (DR-035.c11); the old witness is kept untagged as
  `choices_stop_at_262144_before`, over `windowChoicesPresets`. Not changed: the dashboard still
  passes `MIN_USABLE_CONTEXT_TOKENS`, not a tuned `min_usable_context_tokens`, because DR-034.c5
  asks every display (terminal, `--doctor`, dashboard) to pass the same floor; using the tuned
  one is a change to all three. That gap was #180 (Context-6), since fixed: all three now pass
  the configured floor.

- **Claim:** DR-035.c11, "`window_choices()` offers the powers of two from AutoSE's minimum to the
  model's maximum"
- **Code:** `src/logic/inference/context_advice.py:247` (`_PRESETS` ends at 262,144)
- **Trigger:** a model whose maximum is 524,288 (or 1,048,576, as 1M-context models publish).
- **Repro:**

  ```python
  from logic.inference.catalog import ModelInfo
  from logic.inference.context_advice import window_choices
  print([c.tokens for c in window_choices(ModelInfo("m", context_length=32768,
        max_context_length=524288, context_length_measured=True), min_usable=8192)])
  ```

  ```
  [8192, 16384, 32768, 65536, 131072, 262144]
  ```

- **Lean (before the fix):** `AutoSE.Context.Advice.choices_stop_at_262144_before`
- **Severity:** low. The larger window can still be set in `.autose/config.yaml`; the picker
  just never offers it.
- **Security:** no
- **Suggested fix:** generate the powers of two from `min_usable` rounded up to a power of two
  up to the maximum (keeping `_UNKNOWN_MAXIMUM_CAP` when the maximum is unknown), instead of a
  fixed tuple. A tuned `min_usable` that is not 8,192 (4,096, say) is also not honoured by the
  fixed presets.

## Context-3: a capped window no longer gets DR-022's warning, #60 (fixed)

- **Fixed** (2026-12-12, #60): DR-022 amended per Discussion #140, so the record now says what the code does. DR-022.c4 is restated and proved by `AutoSE.Context.Advice.too_small_window_warns`; the old witness is kept untagged as `capped_window_no_warning_before`, and the repro is an ordinary test.

- **Claim:** DR-022.c4, "When `max_context_length` exceeds `context_length`, session setup emits a
  warning naming both numbers and quoting `OLLAMA_CONTEXT_LENGTH=32768 ollama serve`."
- **Code:** `src/logic/session.py:1624-1653` (`_capability_warnings` warns only at DR-034's
  `warning`/`blocking`, and its remedy for Ollama is AutoSE's YAML since DR-035)
- **Trigger:** `ModelInfo(context_length=32768, max_context_length=262144)` on `ollama`.
- **Repro:**

  ```python
  from logic.inference.catalog import ModelInfo
  from logic.session import _capability_warnings
  print(_capability_warnings(ModelInfo("m", context_length=32768, max_context_length=262144), "ollama"))
  print(_capability_warnings(ModelInfo("m", context_length=16384, max_context_length=262144), "ollama"))
  ```

  ```
  ()
  ("'m': 16,384 tokens (assumed: ...) works, but ... Raise it to 32,768 from the dashboard's CTX panel, or with `inference.context_limit: 32768` in .autose/config.yaml.",)
  ```

- **Lean:** `AutoSE.Context.Advice.capped_window_no_warning`
- **Severity:** low. This is the behaviour DR-034 and DR-035 chose on purpose; DR-022's sentence
  was never amended, so the record and the code disagree.
- **Security:** no
- **Suggested fix:** documentation, not code: mark the sentence in DR-022 as refined by DR-034
  and DR-035 (and retire DR-022.c4 in the register, or rescope it to the advice table).

## Context-4: `adopt_context_window` is not the one place the window is decided, #60 (fixed)

- **Fixed** (2026-12-12, #60): DR-035 amended per Discussion #140, so the record now says what the code does. DR-035.c4 is restated and proved by `AutoSE.Context.Facts.window_decided_in_two_named_places`; the old witness is kept untagged as `two_places_decide_the_window_before`, and the repro is an ordinary test.

- **Claim:** DR-035.c4, "`adopt_context_window()` is the one place a session's window is decided."
- **Code:** `src/logic/session.py:1137` (`Session.match_loaded_window` sets
  `self._inference.with_context_limit(tokens)` directly)
- **Trigger:** any turn on Ollama where nobody chose the window and the model is loaded at a
  different usable window (DR-059).
- **Repro:** the AST scan in `tests/model/test_differential_context.py::scan_source` lists the
  functions in `src/` that call `with_context_limit`:

  ```
  ['logic.session.Session.match_loaded_window', 'logic.session.adopt_context_window']
  ```

- **Lean:** `AutoSE.Context.Facts.two_places_decide_the_window` (the fact table is checked
  against the source by `test_fact_tables_match_source`)
- **Severity:** low. DR-059 added the second place deliberately and its rules are proved
  (DR-059.c1-c3); the risk is that a future change to DR-035's rules in `adopt_context_window`
  (the cap, the GPU-share handling) silently misses the matched path.
- **Security:** no
- **Suggested fix:** route the match through `adopt_context_window(…, explicit=tokens)` and then
  restore the measured GPU share, or amend DR-035 to name both places.

## Context-5: a window below the floor is noted "AutoSE's minimum", #122 (fixed)

- Fixed by the PR for #122: `window_choices` notes a window below `min_usable` (only the window in
  use can be one) "below AutoSE's minimum — too small for AutoSE to work in". DR-035 is amended to
  say so (DR-035.c15). Lean proves DR-035.c14 (`notes_say_what_the_window_means`: each note
  against where the window stands) and DR-035.c15 (`below_minimum_offered_and_noted`); the old
  witness is kept untagged as `below_minimum_labelled_minimum_before`, over
  `windowChoicesBefore`, and the same input is `below_minimum_noted_after`. The test is kept as a
  regression test. The record below is as found.

Found while reviewing #114. Lean: `AutoSE.Context.Advice.below_minimum_labelled_minimum`.

- **Claim** DR-035.c14 (added): "each with a note about what it means here: the minimum, tight,
  room for every stage, …".
- **Code** `window_choices` picks the note against `comfortable // 2`, never `min_usable`; the
  window in use is always offered, so 4,096 under an 8,192 floor is "AutoSE's minimum" while
  the verdict above says it is below what AutoSE needs.
- **Repro** `test_a_window_below_the_minimum_is_not_labelled_the_minimum`.
- **Severity** low. **Security** no.
- **Fix** a note of its own for a window below `min_usable`.

## Context-6: the CTX panel judges against a different floor from the one the session refuses at, #180 (fixed)

- Fixed by the PR for #180–#182: `ContextTuning.usable_floor()` (0 when the floor is off) and
  `Session.context_floor` give the configured floor, and every place that shows the verdict
  passes it: the CTX panel (`_context_payload`, for the verdict and the window choices),
  `--doctor` (`_context_advisories`, from `diagnose`'s config) and the terminal's warnings
  (`_capability_warnings`, from each setup's config), as the refusal does. Their "below the N
  AutoSE needs" texts use it too. With the floor off (0), the panel's window choices still start
  at AutoSE's default minimum. Lean proves CODE.advice-floor
  (`shown_verdict_uses_configured_floor`, over the fact tables `adviseCalls` and the new
  `floorSources`, both checked against `src/`); the witness is kept untagged as
  `shown_verdict_ignores_configured_floor_before`. The repro is kept as a regression test. The
  record below is as found.

Found while reviewing #174 (#122). Lean: `AutoSE.Context.Facts.shown_verdict_ignores_configured_floor`
(now `shown_verdict_ignores_configured_floor_before`).

- **Claim** CODE.advice-floor (added), `advise_context`'s docstring: "``min_usable`` is the floor
  below which the session refuses to run (``tuning.context.min_usable_context_tokens``), passed in
  so the advice and the refusal can never disagree about where it is."
- **Code** `_context_payload` (`src/gui/bridge.py`), `--doctor` (`_context_advisories`) and the
  terminal's warnings (`_capability_warnings`) pass the constant `MIN_USABLE_CONTEXT_TOKENS`.
  `Session._require_usable_context` and `Session.set_context_window` use the configured floor.
- **Trigger** `tuning.context.min_usable_context_tokens` set to anything but 8,192. Above it, a
  window the panel calls fine is refused, and the panel offers windows `set_context_window`
  refuses. At `-1`, the panel says a window is too small that runs go ahead in.
- **Repro** `test_the_ctx_panel_judges_against_the_floor_the_session_refuses_at`: floor 65,536,
  served 32,768 of 131,072; the session refuses, the panel's level is `info`.
- **Severity** low: the default config does not reach it. **Security** no.
- **Fix** pass the session's effective floor to every display site, or drop the claim from the
  docstring.

## Context-6, follow-up: the floor among the choices, and the floor off

Two gaps the review of #184 left, settled by the person (via the coordinator) and fixed in a
follow-up PR. A configured floor that is not a power of two, such as 50,000, was suggested by the
verdict but never offered. `window_choices` now offers it too, and marks it suggested (DR-035
amended: c16, `choices_are_the_powers_of_two_and_the_floor`; c11 re-proved as
`choices_are_the_powers_of_two`). With the floor off, an explicit window below 8,192 was noted
"below AutoSE's minimum — too small for AutoSE to work in" against the 8,192 the list starts at,
though a run in it goes ahead. The panel now passes the floor (0) and starts the list at 8,192 with
`lowest`; such a window is noted "below AutoSE's default minimum — the floor is off, so a run goes
ahead" (c17, `floor_off_choices`).

## Context-7: the floor among the window choices is noted "more room for long runs", #197 (fixed)

- Fixed by the PR for #197–#200: `window_choices` notes the floor's own row (with the floor off,
  the default minimum's) as AutoSE's minimum, whatever its size; above 32,768 its words are
  "AutoSE's minimum, as configured — no run here goes ahead in less". A window above the floor is
  tight, room or more room against 32,768, so with a floor of 4,096 an 8,192 window is now
  "tight". DR-035 is amended (DR-035.c18). Lean proves c14 again over the new rule
  (`notes_say_what_the_window_means`: the minimum is exactly the floor's row) and c18
  (`floor_row_is_the_minimum`, the floor off too); the input is kept as
  `floor_noted_more_room_before`, over `windowChoices180`. The repro is a regression test now.
  The record below is as found.

Found while reviewing #194 (#180's follow-up). No Lean witness: the notes' words are not modelled.

- **Claim** DR-035: `window_choices()` offers windows "each with a note about what it means here:
  the minimum, tight, room for every stage, or more room at a cost …".
- **Code** `window_choices` picks each note against `comfortable` (32,768): below half of it is
  "AutoSE's minimum", up to it "tight", at it "room for every stage", above it "more room for
  long runs". A floor above 32,768 is offered (any value since #194) and marked suggested, but
  noted "more room for long runs; …", the note of 131,072 too.
- **Trigger** `tuning.context.min_usable_context_tokens` above 32,768 (65,536, 50,000), and a
  window in use below it. The CTX panel passes the configured floor since #184; before #194 a
  65,536 floor did this too.
- **Repro** `test_the_floor_among_the_choices_is_noted_as_the_minimum`.
- **Severity** low: a non-default floor. The suggested row says it is a luxury when it is the
  least a run needs. **Security** no.
- **Fix** note a choice equal to `min_usable` as AutoSE's minimum, whatever its size, before the
  comparisons with `comfortable`.

## Context-8: the suggested window is not among the choices, #198 (fixed)

- Fixed by the PR for #197–#200: `window_choices` offers the suggested window,
  `max(min_usable, min(comfortable, ceiling))`, whenever it is within the maximum, as it offers
  the floor, so the row the panel marks is always there. DR-035.c16 is amended to say so and
  re-proved (`suggested_is_always_a_row`: exactly the powers of two, the floor, the suggested
  window and the window in use; and with the floor within the maximum, a row is the suggested
  window and is marked, for a model that publishes a maximum at or above the floor). A maximum
  below 32,768 is noted "tight for craft and forge, but the most this model holds", and the
  verdict calls it "the model's maximum" rather than "room for every stage". With the floor off
  and a maximum below 8,192, that maximum is offered, noted below the default minimum: DR-035.c19
  refines c17 to say so, and `Facts.floor_off_panel` proves it. The input is kept as
  `suggested_not_offered_before`. Not covered: with no published maximum and a floor above
  131,072, the verdict suggests the floor but the list stops at 131,072, as before. The record
  below is as found.

Found while reviewing #194. No Lean witness: `window_choices`'s offered set is modelled
(DR-035.c11), but no claim ties it to the suggestion.

- **Claim** DR-035: "The dashboard's context panel shows them, marks the one in use and the
  suggested one".
- **Code** `window_choices` marks `max(min_usable, min(comfortable, ceiling))` as suggested, and
  `advise_context` recommends the same window. When the model's maximum is below 32,768 and not
  a power of two, that is the maximum, but the choices are the powers of two up to it, the floor
  (since #194) and the window in use; the maximum is none of them.
- **Trigger** a model with a maximum such as 20,000, served below it (a configured
  `inference.context_limit`, or a smaller window picked in the panel).
- **Repro** `test_the_suggested_window_is_among_the_choices`: served 8,192 of 20,000; the verdict
  suggests 20,000; the choices are 8,192 and 16,384, none suggested.
- **Severity** low: small models only. The panel recommends a window it does not let the person
  pick. **Security** no.
- **Fix** add the suggested window to the offered set, as #194 does for the floor (or offer the
  model's maximum whenever it is not a power of two).

## Abstractions worth knowing

- **Safety factor.** `_message_budget` computes `math.floor(input_budget / safety_factor)` in
  floating point. The model uses the exact rational (`11/10` for 1.1). Python's value is never
  above the exact one and at most one below it (33 / 1.1 gives 29, not 30); the differential test
  asserts that bracket and `test_float_safety_factor_never_exceeds_the_rational` checks it over a
  range, so DR-010's soundness theorem (proved for the larger exact budget) holds for Python too.
- **Estimates are additive** in the model (`AutoSE.Context.est`); Python estimates the JSON of
  the whole list. DR-010.c1 is proved over the model's `prepare` (first fit of a call, no cached
  window start, the omission notice not modelled), as the existing `_fit` mirror is.
- **GPU share** is the exact pair `(size_vram, size)`; `< 0.999` is compared exactly.
- **YAML (DR-059.c7)** is proved over parse/dump oracles, assuming `safe_load(safe_dump(d)) == d`.
  The line editor's refusal list itself is not mirrored; correctness does not depend on it,
  since anything it lets through is checked by parsing. Note that `_means` compares with Python
  `==`, which equates `True`, `1` and `1.0`; no path of the editor was found that renders a value
  of a different type, so this is not a finding.

## Observations on existing code (not claims in this cluster)

- `advise_context`'s docstring says `min_usable` is "the floor below which the session refuses to
  run (`tuning.context.min_usable_context_tokens`), passed in so the advice and the refusal can
  never disagree". Every display caller (`_capability_warnings`, `_context_payload`,
  `_context_advisories`) passes the constant `MIN_USABLE_CONTEXT_TOKENS`, while
  `_require_usable_context` passes the tuned floor. With a tuned floor of 16,384 and a measured
  12,000-token window, the run is refused while the dashboard shows `warning`, not `blocking`.
  (DR-034.c5, "the terminal, `--doctor` and the dashboard show the same verdict", still holds:
  the three displays agree with each other; the refusal is the odd one out.)
- Existing mirror `AutoSE.Context.fit` (`spec/AutoSEModel/Context.lean`): no problem found. Its
  `target` parameter is free; `fit_le` in `Context/Budget.lean` needs `target ≤ budget`, which
  `prepare` guarantees (`max(1, floor(0.75 · budget))` with a positive budget).
