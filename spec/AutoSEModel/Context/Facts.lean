/-
Structural facts about the window code, mirrored from the source as tables. Each table is
recomputed from `src/` with `ast` by `tests/model/test_differential_context.py` and compared with
the copy here (exported through `autose-model`'s `context_facts`), so drift fails a test.
-/
import AutoSEModel.Context.Advice
import AutoSEModel.Context.Window

namespace AutoSE.Context.Facts
open AutoSE.Context.Advice

/-! ### DR-034: one pure verdict -/

/-- Every import of `src/logic/inference/context_advice.py`: (module, names imported). -/
def adviceImports : List (String × List String) :=
  [("__future__", ["annotations"]), ("dataclasses", ["dataclass"]), ("typing", ["Any", "Literal"]),
   ("logic.inference.catalog", ["ModelInfo"]), ("settings", ["DEFAULT", "Default", "setting"])]

/-- Modules (or names) whose use would mean I/O. -/
def ioNames : List String :=
  ["os", "io", "pathlib", "socket", "subprocess", "urllib", "urllib.request", "http", "json",
   "time", "fetch_json", "open", "logic.inference.registry", "logic.inference.ollama"]

/-- Every call of `advise_context` in `src/`: (enclosing function, the `min_usable` argument as
written). -/
def adviseCalls : List (String × String) :=
  [("gui.bridge._context_payload", "floor"),
   ("logic.diagnostics._context_advisories", "floor"),
   ("logic.diagnostics._context_advisories", "floor"),
   ("logic.session.Session._require_usable_context", "floor"),
   ("logic.session._capability_warnings", "floor")]

/-- Where each of those `floor`s comes from (#180): the expression assigned to it in the
function, or, where it is a parameter, what each caller passes, as written. -/
def floorSources : List (String × String) :=
  [("gui.bridge._context_payload", "session.context_floor"),
   ("logic.diagnostics.diagnose", "config.tuning.context.usable_floor()"),
   ("logic.session.Session._require_usable_context", "self.context_floor"),
   ("logic.session.SessionSetup.with_model", "self.config.tuning.context.usable_floor()"),
   ("logic.session._setup_on_named_endpoint", "config.tuning.context.usable_floor()"),
   ("logic.session.setup_for_provider", "config.tuning.context.usable_floor()"),
   ("logic.session.setup_from_config", "config.tuning.context.usable_floor()"),
   ("logic.session.setup_from_config", "config.tuning.context.usable_floor()")]

/-- Every call of `window_choices` in `src/`: (enclosing function, `min_usable`, `lowest`), as
written (#180). -/
def windowChoicesCalls : List (String × String × String) :=
  [("gui.bridge._context_payload", "floor", "None if floor else MIN_USABLE_CONTEXT_TOKENS")]

/-- The expressions that read the configured floor: `ContextTuning.usable_floor()` of the
configuration, or `Session.context_floor`, which returns it for the session's own tuning (the
configuration's, `tuning=setup.config.tuning`). -/
def readsConfiguredFloor : List String :=
  ["config.tuning.context.usable_floor()", "self.config.tuning.context.usable_floor()",
   "session.context_floor", "self.context_floor"]

/-- The calls whose verdict is shown: the dashboard, `--doctor`, the terminal's pre-flight
warnings. (`_require_usable_context` builds a refusal message from the recommended window.) -/
def displaySites : List String :=
  ["gui.bridge._context_payload", "logic.diagnostics._context_advisories",
   "logic.session._capability_warnings"]

/-- DR-034: `advise_context` does no I/O (it imports nothing that could, and only `ModelInfo`
from the catalog), and every place that shows its verdict passes `floor`, read in every case from
the configured floor (`floorSources`, #180), so for
the same model and runtime the terminal, `--doctor` and the dashboard compute the same verdict:
the one value of the pure function `advise`. -/
@[dr_claim "DR-034.c5"]
theorem one_pure_verdict :
    (∀ imp ∈ adviceImports, imp.1 ∉ ioNames ∧ ∀ n ∈ imp.2, n ∉ ioNames) ∧
    (∀ c ∈ adviseCalls, c.1 ∈ displaySites → c.2 = "floor") ∧
    (∀ src ∈ floorSources, src.2 ∈ readsConfiguredFloor) ∧
    (∀ (i : MInfo) (p : String) (adj : Bool) (_s₁ _s₂ : String),
      advise i p minUsableTokens comfortableTokens adj =
        advise i p minUsableTokens comfortableTokens adj) := by
  refine ⟨by decide, by decide, by decide, fun _ _ _ _ _ => rfl⟩

/-! ### DR-035: the registry, never a provider name -/

/-- Every function in `src/` that sets an `InferenceSettings.context_limit` through
`with_context_limit(…)`. -/
def windowSites : List String :=
  ["logic.session.Session.match_loaded_window", "logic.session.adopt_context_window"]

/-- Every comparison in `src/` between a value and a registered provider's name as a string
literal (`== "ollama"`, `in ("vllm", …)`): (enclosing function, literal). The one entry
reuses a saved API key only for the provider it was saved under; it does not ask
about the window. -/
def providerNameComparisons : List (String × String) :=
  [("gui.bridge.SessionBridge.connect", "openai-compatible")]

/-- Every reader of the per-runtime window behaviour: functions that call
`serves_requested_window(…)` or read `.serves_requested_window` (the registry). -/
def servesReaders : List String :=
  ["gui.bridge.SessionBridge.save_context_default", "gui.bridge._context_payload",
   "gui.bridge._setup_with_window", "gui.payloads.connection_payload",
   "logic.connections._connection", "logic.connections.list_connections",
   "logic.diagnostics._context_advisories",
   "logic.session.Session._explicit_window", "logic.session.Session._require_usable_context",
   "logic.session.Session.match_loaded_window", "logic.session.Session.set_context_window",
   "logic.session._capability_warnings", "logic.session.adopt_context_window",
   "logic.session.serves_requested_window"]

/-- DR-035: no code that needs to know whether a runtime serves the requested window compares
a provider name: no function that decides the window or reads the registry's answer does. The
window code asks the registry, and the registry is where the one runtime that serves a
requested window says so. -/
@[dr_claim "DR-035.c3"]
theorem asks_the_registry :
    (∀ c ∈ providerNameComparisons, c.1 ∉ windowSites ∧ c.1 ∉ servesReaders) ∧
    "logic.session.adopt_context_window" ∈ servesReaders ∧
    "logic.session.Session.set_context_window" ∈ servesReaders ∧
    "logic.session.Session.match_loaded_window" ∈ servesReaders ∧
    Window.registry.filter (·.2) = [("ollama", true)] := by decide

/-! ### DR-035: where a session's window is decided -/

/-- Before #60: DR-035 said "`adopt_context_window()` is the one place a session's window is
decided." Since DR-059, `match_loaded_window` decides it too, setting the limit directly. Kept as
the record of the finding. -/
theorem two_places_decide_the_window_before :
    windowSites.any (· ≠ "logic.session.adopt_context_window") = true := by decide

/-- DR-035 (amended, #60): `adopt_context_window()` decides the window when the session starts,
and `Session.match_loaded_window` is the one other place that sets it (DR-059). -/
@[dr_claim "DR-035.c4"]
theorem window_decided_in_two_named_places :
    windowSites.length = 2 ∧ "logic.session.adopt_context_window" ∈ windowSites ∧
      "logic.session.Session.match_loaded_window" ∈ windowSites := by decide

/-! ### The floor the shown verdict is judged against -/

/-- `advise_context`'s docstring: "``min_usable`` is the floor below which the session refuses to
run (``tuning.context.min_usable_context_tokens``), passed in so the advice and the refusal can
never disagree about where it is." Every call passes `floor`, and every `floor` is the configured
one: `ContextTuning.usable_floor()` of the configuration the session was built from (0 when the
floor is off), which is also what the refusal uses (#180). With one floor, the verdict's level is
the refusal's: `blocking` exactly when the served window is below it (DR-034.c1). -/
@[dr_claim "CODE.advice-floor"]
theorem shown_verdict_uses_configured_floor :
    (∀ c ∈ adviseCalls, c.2 = "floor") ∧
    (∀ s ∈ floorSources, s.2 ∈ readsConfiguredFloor) ∧
    (∀ c ∈ adviseCalls, ∃ s ∈ floorSources, s.1 = c.1 ∨
      (c.1 = "logic.session._capability_warnings" ∧ s.1 = "logic.session.setup_from_config") ∨
      (c.1 = "logic.diagnostics._context_advisories" ∧ s.1 = "logic.diagnostics.diagnose")) := by
  decide

/-- Before #180: the places that showed the verdict passed the constant. -/
def adviseCallsBefore : List (String × String) :=
  [("gui.bridge._context_payload", "MIN_USABLE_CONTEXT_TOKENS"),
   ("logic.diagnostics._context_advisories", "MIN_USABLE_CONTEXT_TOKENS"),
   ("logic.diagnostics._context_advisories", "MIN_USABLE_CONTEXT_TOKENS"),
   ("logic.session.Session._require_usable_context", "floor"),
   ("logic.session._capability_warnings", "MIN_USABLE_CONTEXT_TOKENS")]

/-- The #180 witness, before the fix, untagged: the dashboard's CTX panel passed the constant
8,192 and the refusal the configured floor. With the floor at 65,536, a model served at 32,768
of 131,072, wholly on the GPU, was refused, while the panel's verdict for it was `info`. -/
theorem shown_verdict_ignores_configured_floor_before :
    ("gui.bridge._context_payload", "MIN_USABLE_CONTEXT_TOKENS") ∈ adviseCallsBefore ∧
    ("logic.session.Session._require_usable_context", "floor") ∈ adviseCallsBefore ∧
    (advise { served := some 32768, measured := true, maximum := some 131072,
              gpu := some (1000, 1000) } "ollama" minUsableTokens comfortableTokens true).level
      = .info ∧
    (advise { served := some 32768, measured := true, maximum := some 131072,
              gpu := some (1000, 1000) } "ollama" 65536 comfortableTokens true).level
      = .blocking := by decide

/-- The same input, after the fix: the panel judges it at the configured 65,536, as the refusal
does, so its verdict is `blocking`. -/
theorem shown_verdict_blocking_after :
    (advise { served := some 32768, measured := true, maximum := some 131072,
              gpu := some (1000, 1000) } "ollama" 65536 comfortableTokens true).level
      = .blocking := by decide

/-- DR-035, amended for #197/#198: "With the floor off, the choices start at the default minimum as
before, and the suggested window is offered too: for a model whose maximum is below 8,192, that
maximum, noted as below the default minimum." (This refines DR-035.c17, the #180 sentence.) The
panel's one call of `window_choices` passes the floor (0 when it is off, `usable_floor`) and, with
it off, `lowest` = `MIN_USABLE_CONTEXT_TOKENS`; with those, the choices are the powers of two from
8,192 to the maximum, the suggested window `min 32768 maximum`, and the window in use; none is
noted below the minimum, and one under 8,192 is noted below the default minimum. That a run then
goes ahead is the refusal's own rule (`_require_usable_context` returns at a floor of 0), which
the model does not mirror. -/
@[dr_claim "DR-035.c19"]
theorem floor_off_panel (i : MInfo) (M t : Nat) (hM : i.maximum = some (M + 1))
    (ht : t < 2 ^ 64) :
    windowChoicesCalls =
      [("gui.bridge._context_payload", "floor", "None if floor else MIN_USABLE_CONTEXT_TOKENS")] ∧
    ("gui.bridge._context_payload", "session.context_floor") ∈ floorSources ∧
    (t ∈ (windowChoices i 0 comfortableTokens (some minUsableTokens)).map (·.tokens) ↔
      ((∃ k, t = 2 ^ k) ∧ minUsableTokens ≤ t ∧ t ≤ M + 1) ∨ (t = min comfortableTokens (M + 1)) ∨
        (i.served = some t ∧ 0 < t)) ∧
    ∀ c ∈ windowChoices i 0 comfortableTokens (some minUsableTokens),
      c.note ≠ .belowMinimum ∧ (c.note = .belowDefault ↔ c.tokens < minUsableTokens) :=
  ⟨rfl, by decide, (floor_off_choices i M t hM ht).1, (floor_off_choices i M t hM ht).2⟩

end AutoSE.Context.Facts
