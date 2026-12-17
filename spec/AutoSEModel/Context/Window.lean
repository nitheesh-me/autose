/-
Who decides the window a session budgets against and asks for (DR-022, DR-035, DR-059):
`serves_requested_window`, `adopt_context_window`, `_configured_window` and the `Session` methods
`context_limit`, `_explicit_window`, `select_model`, `set_context_window`, `match_loaded_window`
(`src/logic/session.py`); `OllamaChatModel._request_body` (`src/logic/inference/ollama_chat.py`);
`SessionBridge.set_context_window` / `save_context_default` / `_require_idle`
(`src/gui/bridge.py`); `save_workspace_context_limit` (`src/logic/config.py`) and
`update_yaml_scalars` (`src/logic/user_config.py`).

Effects are oracle inputs: what `/api/ps` says (`loaded`, `none` when the model is not loaded,
the runtime cannot say, or the server cannot be reached: `_loaded_window` folds all three into
`None`), whether a path is a link, what the line editor returned and what parsing gives.
Provider names are taken already normalised (`strip().lower()`).
-/
import AutoSEModel.Context.Advice

namespace AutoSE.Context.Window
open AutoSE.Context.Advice

/-- The registry's `serves_requested_window` flag per provider (`registry.py`). -/
def registry : List (String × Bool) :=
  [("ollama", true), ("ollama-cloud", false), ("lm-studio", false), ("vllm", false),
   ("llama-cpp", false), ("openai-compatible", false), ("campus", false)]

@[py_mirror "logic.session.serves_requested_window"]
def serves (provider : String) : Bool := (registry.lookup provider).getD false

/-- The window before the cap: the explicit one, else the reported one when comfortable, else
32k (`info.context_length and info.context_length >= COMFORTABLE` is `s ≥ 32768`). -/
def baseWindow (info : Option MInfo) (explicit : Option Nat) : Nat :=
  match explicit with
  | some (e + 1) => e + 1
  | _ => match info.bind (·.served) with
    | some s => if comfortableTokens ≤ s then s else comfortableTokens
    | none => comfortableTokens

/-- `if maximum: window = min(window, maximum)`. -/
def cap (maximum : Option Nat) (w : Nat) : Nat :=
  match maximum with
  | some (m + 1) => min w (m + 1)
  | _ => w

/-- `adopt_context_window(inference, info, explicit=)`: the new `context_limit` and `ModelInfo`. -/
@[py_mirror "logic.session.adopt_context_window"]
def adopt (srv : Bool) (limit : Option Nat) (info : Option MInfo) (explicit : Option Nat) :
    Option Nat × Option MInfo :=
  if !srv then
    if truthy explicit then (explicit, info)
    else match info with
      | some i => if truthy i.served then (i.served, info) else (limit, info)
      | none => (limit, info)
  else
    let window := cap (info.bind (·.maximum)) (baseWindow info explicit)
    match info with
    | none => (some window, none)
    | some i =>
      let observed := i.measured && i.served == some window
      (some window, some { i with served := some window, measured := true,
                                  gpu := if observed then i.gpu else none })

theorem baseWindow_pos (info : Option MInfo) (explicit : Option Nat) : 0 < baseWindow info explicit := by
  unfold baseWindow
  split
  · omega
  · split
    · split <;> (unfold comfortableTokens at *; omega)
    · decide

theorem cap_pos (m : Option Nat) (w : Nat) (h : 0 < w) : 0 < cap m w := by
  unfold cap; split <;> omega

theorem adopt_true_fst (limit : Option Nat) (info : Option MInfo) (explicit : Option Nat) :
    (adopt true limit info explicit).1 = some (cap (info.bind (·.maximum)) (baseWindow info explicit)) := by
  cases info <;> rfl

/-! ### DR-035: how the window is chosen -/

/-- DR-035: a configured `inference.context_limit` wins (capped only by the model's maximum). -/
@[dr_claim "DR-035.c5"]
theorem configured_wins (limit : Option Nat) (info : Option MInfo) (e : Nat) :
    (adopt true limit info (some (e + 1))).1 = some (cap (info.bind (·.maximum)) (e + 1)) := by
  rw [adopt_true_fst]; rfl

/-- DR-035: else the reported window, when it is at least 32k (capped like any window). -/
@[dr_claim "DR-035.c6"]
theorem reported_when_comfortable (limit : Option Nat) (i : MInfo) (s : Nat)
    (hs : i.served = some s) (hc : comfortableTokens ≤ s) :
    (adopt true limit (some i) none).1 = some (cap i.maximum s) := by
  rw [adopt_true_fst]
  simp [baseWindow, hs, hc]

/-- DR-035: always capped at the model's maximum. -/
@[dr_claim "DR-035.c7"]
theorem capped_at_maximum (limit explicit : Option Nat) (i : MInfo) (m : Nat)
    (hm : i.maximum = some (m + 1)) :
    ∃ w, (adopt true limit (some i) explicit).1 = some w ∧ w ≤ m + 1 := by
  rw [adopt_true_fst]
  refine ⟨_, rfl, ?_⟩
  simp only [Option.bind_some, hm, cap]
  exact Nat.min_le_right _ _

/-- DR-035: a GPU share measured at a different window is dropped; one measured at the window
adopted is kept. -/
@[dr_claim "DR-035.c8"]
theorem gpu_share_dropped (limit explicit : Option Nat) (i : MInfo) :
    match adopt true limit (some i) explicit with
    | (some w, some i') =>
      i'.served = some w ∧ i'.measured = true ∧
      i'.gpu = (if i.measured && i.served == some w then i.gpu else none)
    | _ => False := by
  simp [adopt]

/-- DR-035: for any other runtime, the configured limit, else the reported window (else what the
settings already said); the `ModelInfo` is untouched. -/
@[dr_claim "DR-035.c9"]
theorem other_runtime_old_rule (limit explicit : Option Nat) (info : Option MInfo) :
    adopt false limit info explicit =
      (if truthy explicit then explicit
       else match info with
         | some i => if truthy i.served then i.served else limit
         | none => limit, info) := by
  unfold adopt
  simp only [Bool.not_false, ite_true]
  split
  · rfl
  · cases info with
    | none => rfl
    | some i => simp only; split <;> rfl

/-- DR-022: `max_context_length` is never a budget. On a runtime that serves what it was started
with, the window does not depend on the maximum at all; on one that serves what it is asked
(DR-035) the maximum only ever lowers the window AutoSE requests. -/
@[dr_claim "DR-022.c1"]
theorem maximum_not_a_budget (limit explicit : Option Nat) (i : MInfo) (m₁ m₂ : Option Nat) :
    (adopt false limit (some { i with maximum := m₁ }) explicit).1 =
      (adopt false limit (some { i with maximum := m₂ }) explicit).1 ∧
    (∀ m w, i.maximum = some (m + 1) → (adopt true limit (some i) explicit).1 = some w →
      w ≤ m + 1) := by
  constructor
  · simp only [adopt, Bool.not_false, ite_true]
    split
    · rfl
    · split <;> rfl
  · intro m w hm h
    obtain ⟨w', h', hle⟩ := capped_at_maximum limit explicit i m hm
    rw [h] at h'; cases h'; exact hle

/-! ### The session -/

structure Sess where
  provider : String
  limit : Option Nat                  -- `_inference.context_limit`
  info : Option MInfo                 -- `_model_info`
  chosen : Option Nat := none         -- `_chosen_window`
  configured : Option Nat := none     -- `_configured_window`
  configuredProvider : String         -- `_configured_provider`
  matched : Bool := false             -- `_window_matched`
  changes : List (Option Nat × Nat) := []   -- `context_window_changed` (previous, tokens)
  rebuilds : Nat := 0                 -- `_rebuild_model` calls (a reload of the chat model)
  deriving DecidableEq, Repr

/-- `Session._explicit_window(provider)`. -/
@[py_mirror "logic.session.Session._explicit_window"]
def explicitWindow (s : Sess) (provider : String) : Option Nat :=
  if truthy s.chosen && serves provider then s.chosen
  else if truthy s.configured && provider == s.configuredProvider then s.configured
  else none

/-- `_configured_window(setup)`: the configured limit, for the configured provider only. -/
@[py_mirror "logic.session._configured_window"]
def configuredWindow (setupProvider configProvider : String) (configured : Option Nat) :
    Option Nat :=
  if setupProvider != configProvider then none else configured

/-- `Session.context_limit()`. -/
@[py_mirror "logic.session.Session.context_limit"]
def contextLimit (s : Sess) : Option Nat :=
  if truthy s.limit then s.limit else s.info.bind (·.served)

/-- The limit `ContextBudget` keeps (`context_limit if context_limit > 0 else None`). -/
def budgetLimit (s : Sess) : Option Nat :=
  match contextLimit s with
  | some (n + 1) => some (n + 1)
  | _ => none

/-- `options.num_ctx` in `OllamaChatModel._request_body`, and its `think` field. -/
@[py_mirror "logic.inference.ollama_chat.OllamaChatModel._request_body"]
def requestNumCtx (limit : Option Nat) : Option Nat :=
  match limit with
  | some (n + 1) => some (n + 1)
  | _ => none

def requestThink (effort : Option String) : Option Bool :=
  if effort == some "none" then some false else none

/-- `Session.select_model(name)` on the same provider: `newInfo` is the catalog's entry. -/
@[py_mirror "logic.session.Session.select_model"]
def selectModel (s : Sess) (newInfo : Option MInfo) : Sess :=
  let (l, i) := adopt (serves s.provider) s.limit newInfo (explicitWindow s s.provider)
  { s with limit := l, info := i, matched := false, rebuilds := s.rebuilds + 1 }

def belowFloor (floor : Option Nat) (tokens : Nat) : Bool :=
  match floor with
  | some f => decide (tokens < f)
  | none => false

def aboveMax (s : Sess) (tokens : Nat) : Bool :=
  match s.info.bind (·.maximum) with
  | some (m + 1) => decide (tokens > m + 1)
  | _ => false

inductive Refusal where
  | fixedWindow | belowMinimum | aboveMaximum | busy | otherProvider | link | outside
  deriving DecidableEq, Repr

/-- `Session.set_context_window(tokens)`; `floor` is `count_limit(min_usable_context_tokens)`. -/
@[py_mirror "logic.session.Session.set_context_window"]
def setContextWindow (s : Sess) (floor : Option Nat) (tokens : Nat) : Except Refusal Sess :=
  if !serves s.provider then .error .fixedWindow
  else if belowFloor floor tokens then .error .belowMinimum
  else if aboveMax s tokens then .error .aboveMaximum
  else
    let s' := { s with chosen := some tokens, matched := false }
    if s.limit == some tokens then .ok s'
    else
      let (l, i) := adopt (serves s.provider) s.limit s.info (some tokens)
      .ok { s' with limit := l, info := i, rebuilds := s.rebuilds + 1,
                    changes := s.changes ++ [(s.limit, tokens)] }

/-- `max(MIN_USABLE_CONTEXT_TOKENS, count_limit(min_usable_context_tokens) or 0)`. -/
def matchFloor (floorTuning : Option Nat) : Nat := max minUsableTokens (orNat floorTuning 0)

/-- `Session.match_loaded_window()`; `loaded` is what `_loaded_window()` returned:
`(context_length, gpu_fraction)`. -/
@[py_mirror "logic.session.Session.match_loaded_window" "logic.session.Session._loaded_window"]
def matchLoaded (s : Sess) (floorTuning : Option Nat) (loaded : Option (Nat × Option (Nat × Nat))) :
    Sess × Bool :=
  if truthy (explicitWindow s s.provider) then (s, false)
  else if !serves s.provider then (s, false)
  else match loaded with
    | none => (s, false)
    | some (tokens, gpu) =>
      if s.limit == some tokens then (s, false)
      else
        if decide (tokens < matchFloor floorTuning) || aboveMax s tokens then (s, false)
        else
          ({ s with limit := some tokens,
                    info := s.info.map fun i =>
                      { i with served := some tokens, measured := true, gpu := gpu },
                    matched := true, rebuilds := s.rebuilds + 1,
                    changes := s.changes ++ [(s.limit, tokens)] }, true)

theorem floor_truthy (t : Nat) (ft : Option Nat) (b : Bool)
    (h : ¬(decide (t < matchFloor ft) || b) = true) : truthy (some t) = true := by
  have h1 : ¬ t < matchFloor ft := by intro h'; apply h; simp [h']
  have h2 : minUsableTokens ≤ matchFloor ft := Nat.le_max_left _ _
  cases t with
  | zero => simp [minUsableTokens] at h2; omega
  | succ => rfl

/-! ### DR-035: the window requested is the window budgeted -/

/-- A window that is requested is the one budgeted: the settings carry a positive limit, or
nothing the budget could fall back on either. -/
def Consistent (limit : Option Nat) (info : Option MInfo) : Prop :=
  truthy limit = true ∨ ∀ i, info = some i → truthy i.served = false

theorem adopt_consistent (srv : Bool) (limit explicit : Option Nat) (info : Option MInfo)
    (h : srv = true ∨ Consistent limit info) :
    Consistent (adopt srv limit info explicit).1 (adopt srv limit info explicit).2 := by
  unfold Consistent at *
  cases srv with
  | false =>
    simp only [adopt, Bool.not_false, ite_true]
    split
    · rename_i he; left; exact he
    · cases info with
      | none =>
        rcases h with h | h | h
        · contradiction
        · left; exact h
        · right; intro j hj; cases hj
      | some i =>
        simp only
        split
        · rename_i hs; left; exact hs
        · rename_i hs
          rcases h with h | h | h
          · contradiction
          · left; exact h
          · right; intro j hj; cases hj; simpa using hs
  | true =>
    left
    rw [adopt_true_fst]
    have := cap_pos (Option.bind info (fun x => x.maximum)) _ (baseWindow_pos info explicit)
    revert this
    generalize cap _ _ = w
    intro hw
    cases w with
    | zero => omega
    | succ => rfl

/-- DR-035: every request carries `options.num_ctx` equal to the `context_limit` the budget
uses. For any session whose window was decided by `adopt_context_window` (start, model switch,
picker) or matched to the loaded model, the window requested and the window budgeted are the
same number, or both absent. -/
@[dr_claim "DR-035.c1"]
theorem num_ctx_is_budget (s : Sess) (h : Consistent s.limit s.info) :
    requestNumCtx s.limit = budgetLimit s := by
  unfold budgetLimit contextLimit requestNumCtx
  unfold Consistent at h
  rcases h with h | h
  · simp only [h, ite_true]
  · cases hl : s.limit with
    | none =>
      simp only [truthy, Bool.false_eq_true, ite_false]
      cases hi : s.info with
      | none => rfl
      | some i =>
        have := h i hi
        simp only [Option.bind_some]
        cases hs : i.served with
        | none => rfl
        | some n => cases n with
          | zero => rfl
          | succ => rw [hs] at this; simp [truthy] at this
    | some n =>
      cases n with
      | succ => simp [truthy]
      | zero =>
        simp only [truthy, Bool.false_eq_true, ite_false]
        cases hi : s.info with
        | none => rfl
        | some i =>
          have := h i hi
          simp only [Option.bind_some]
          cases hs : i.served with
          | none => rfl
          | some n => cases n with
            | zero => rfl
            | succ => rw [hs] at this; simp [truthy] at this

/-- …and the invariant behind it holds after every way the window changes on a runtime that
serves the window it is asked for. -/
theorem window_transitions_consistent (s : Sess) (floor : Option Nat) (tokens : Nat)
    (loaded : Option (Nat × Option (Nat × Nat))) (newInfo : Option MInfo)
    (hsrv : serves s.provider = true) :
    Consistent (selectModel s newInfo).limit (selectModel s newInfo).info ∧
    (∀ s', setContextWindow s floor tokens = .ok s' → Consistent s.limit s.info →
      Consistent s'.limit s'.info) ∧
    (Consistent s.limit s.info →
      Consistent (matchLoaded s floor loaded).1.limit (matchLoaded s floor loaded).1.info) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [selectModel]
    exact adopt_consistent _ _ _ _ (Or.inl hsrv)
  · intro s' hs hinv
    unfold setContextWindow at hs
    simp only [hsrv, Bool.not_true, Bool.false_eq_true, ite_false] at hs
    split at hs
    · contradiction
    · split at hs
      · contradiction
      · split at hs
        · simp only [Except.ok.injEq] at hs; subst hs; exact hinv
        · simp only [Except.ok.injEq] at hs; subst hs
          exact adopt_consistent _ _ _ _ (Or.inl rfl)
  · intro hinv
    unfold matchLoaded
    repeat' split
    all_goals first
      | exact hinv
      | (left; exact floor_truthy _ floor _ (by assumption))

/-- DR-035: `reasoning_effort: "none"` becomes `think: false`; any other effort sends nothing. -/
@[dr_claim "DR-035.c2"]
theorem none_effort_is_think_false (e : Option String) :
    requestThink (some "none") = some false ∧ (e ≠ some "none" → requestThink e = none) := by
  refine ⟨rfl, ?_⟩
  intro h; simp [requestThink, h]

/-- DR-035: the picker refuses a runtime that cannot honour a window, a size below the minimum,
and one above the model's maximum; an accepted change emits `context_window_changed`. -/
@[dr_claim "DR-035.c10"]
theorem set_window_refusals (s : Sess) (floor : Option Nat) (tokens : Nat) :
    (serves s.provider = false → setContextWindow s floor tokens = .error .fixedWindow) ∧
    (serves s.provider = true → ∀ f, floor = some f → tokens < f →
      setContextWindow s floor tokens = .error .belowMinimum) ∧
    (serves s.provider = true → (∀ f, floor = some f → f ≤ tokens) →
      ∀ m, s.info.bind (·.maximum) = some (m + 1) → m + 1 < tokens →
      setContextWindow s floor tokens = .error .aboveMaximum) ∧
    (∀ s', setContextWindow s floor tokens = .ok s' → s.limit ≠ some tokens →
      s'.changes = s.changes ++ [(s.limit, tokens)]) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [setContextWindow, h]
  · intro h f hf hlt; simp [setContextWindow, h, hf, hlt, belowFloor]
  · intro h hfl m hm hlt
    have hb : belowFloor floor tokens = false := by
      cases floor with
      | none => rfl
      | some f => have := hfl f rfl; simp [belowFloor]; omega
    have ha : aboveMax s tokens = true := by simp [aboveMax, hm]; omega
    simp [setContextWindow, h, hb, ha]
  · intro s' hs hne
    unfold setContextWindow at hs
    split at hs
    · contradiction
    · split at hs
      · contradiction
      · split at hs
        · contradiction
        · split at hs
          · rename_i heq; simp at heq; exact absurd heq hne
          · simp only [Except.ok.injEq] at hs; subst hs; rfl

/-! ### DR-059: match the loaded window when nobody chose one -/

/-- DR-059: the window changes exactly when nobody chose one, the runtime serves the window a
request asks for, and the model is loaded at a different window between AutoSE's minimum usable
and the model's maximum. -/
@[dr_claim "DR-059.c1" "DR-059.c9" "DR-059.c10"]
theorem match_changes_iff (s : Sess) (ft : Option Nat) (loaded : Option (Nat × Option (Nat × Nat))) :
    (matchLoaded s ft loaded).2 = true ↔
      (truthy (explicitWindow s s.provider) = false ∧ serves s.provider = true ∧
       ∃ t g, loaded = some (t, g) ∧ s.limit ≠ some t ∧ matchFloor ft ≤ t ∧
         aboveMax s t = false) := by
  unfold matchLoaded
  constructor
  · intro h
    split at h
    · simp at h
    · rename_i hx
      split at h
      · simp at h
      · rename_i hsv
        split at h
        · simp at h
        · rename_i tokens gpu
          split at h
          · simp at h
          · rename_i hne
            split at h
            · simp at h
            · rename_i hok
              simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Bool.not_eq_true] at hok
              exact ⟨by simpa using hx, by simpa using hsv, tokens, gpu, rfl, by simpa using hne,
                Nat.le_of_not_gt hok.1, hok.2⟩
  · rintro ⟨hx, hsv, t, g, rfl, hne, hf, hm⟩
    have h1 : (s.limit == some t) = false := by simpa using hne
    have h2 : (decide (t < matchFloor ft) || aboveMax s t) = false := by
      simp only [hm, Bool.or_false, decide_eq_false_iff_not]; omega
    simp [hx, hsv, h1, h2]

/-- DR-059: otherwise nothing changes — a model that is not loaded or a server that cannot be
reached (`loaded = none`), or a window below the minimum, leaves the session exactly as it was. -/
@[dr_claim "DR-059.c2"]
theorem otherwise_nothing_changes (s : Sess) (ft : Option Nat)
    (loaded : Option (Nat × Option (Nat × Nat))) :
    (matchLoaded s ft loaded).2 = false → (matchLoaded s ft loaded).1 = s := by
  unfold matchLoaded
  repeat' split
  all_goals simp

/-- DR-059: an explicit choice always wins. A window configured for the session's provider is
never matched away, and survives a model switch: the new model gets that window (capped at its
maximum where AutoSE chooses the window, as DR-035 caps every window). -/
@[dr_claim "DR-059.c3"]
theorem configured_survives (s : Sess) (ft : Option Nat)
    (loaded : Option (Nat × Option (Nat × Nat))) (newInfo : Option MInfo) (c : Nat)
    (hc : s.configured = some (c + 1)) (hp : s.provider = s.configuredProvider)
    (hch : truthy s.chosen = false) :
    matchLoaded s ft loaded = (s, false) ∧
    (selectModel s newInfo).limit = (adopt (serves s.provider) s.limit newInfo (some (c + 1))).1 ∧
    configuredWindow "ollama" "ollama" (some (c + 1)) = some (c + 1) := by
  have hx : explicitWindow s s.provider = some (c + 1) := by
    unfold explicitWindow; rw [hch]; simp [hc, truthy, hp]
  refine ⟨?_, ?_, rfl⟩
  · simp [matchLoaded, hx, truthy]
  · simp [selectModel, hx]

/-- DR-059: choosing the window already in use marks it as chosen, with no reload and no event. -/
@[dr_claim "DR-059.c4"]
theorem choosing_current_is_quiet (s s' : Sess) (floor : Option Nat) (t : Nat)
    (hl : s.limit = some t) (h : setContextWindow s floor t = .ok s') :
    s'.chosen = some t ∧ s'.limit = s.limit ∧ s'.rebuilds = s.rebuilds ∧ s'.changes = s.changes := by
  unfold setContextWindow at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · split at h
      · contradiction
      · simp only [hl, beq_self_eq_true, ite_true, Except.ok.injEq] at h
        subst h
        exact ⟨rfl, hl.symm, rfl, rfl⟩

/-! ### The dashboard's window actions (DR-035, DR-059) -/

structure Live where
  running : Bool
  sess : Sess
  deriving DecidableEq, Repr

/-- `SessionBridge._require_idle`. -/
@[py_mirror "gui.bridge.SessionBridge._require_idle"]
def requireIdle (l : Live) : Except Refusal Unit :=
  if l.running then .error .busy else .ok ()

/-- `SessionBridge.set_context_window`. -/
@[py_mirror "gui.bridge.SessionBridge.set_context_window"]
def bridgeSetWindow (l : Live) (floor : Option Nat) (tokens : Nat) : Except Refusal Live := do
  requireIdle l
  let s ← setContextWindow l.sess floor tokens
  return { l with sess := s }

/-- DR-035: a window change is refused while that session is running a turn. -/
@[dr_claim "DR-035.c12"]
theorem set_window_refused_while_running (l : Live) (floor : Option Nat) (tokens : Nat)
    (h : l.running = true) : bridgeSetWindow l floor tokens = .error .busy := by
  simp [bridgeSetWindow, requireIdle, h, bind, Except.bind]

/-- `save_workspace_context_limit`'s checks: `dirLink`/`fileLink` are `.autose` and
`.autose/config.yaml` being symlinks, `outside` the resolved parent not under the root. `true`
is a write. -/
@[py_mirror "logic.config.save_workspace_context_limit"]
def saveWorkspace (tokens : Nat) (dirLink fileLink outside : Bool) : Except Refusal Unit :=
  if tokens = 0 then .error .belowMinimum
  else if dirLink || fileLink then .error .link
  else if outside then .error .outside
  else .ok ()

/-- DR-059: a `.autose` directory or file that is a link is refused rather than written through. -/
@[dr_claim "DR-059.c5"]
theorem link_refused (tokens : Nat) (dirLink fileLink outside : Bool)
    (h : dirLink = true ∨ fileLink = true) (ht : 0 < tokens) :
    saveWorkspace tokens dirLink fileLink outside = .error .link := by
  have : tokens ≠ 0 := by omega
  rcases h with h | h <;> simp [saveWorkspace, h, this]

/-- `SessionBridge.save_context_default`: `configProvider` is the configured provider, and the
file system facts are as in `saveWorkspace`. -/
@[py_mirror "gui.bridge.SessionBridge.save_context_default"]
def bridgeSaveDefault (l : Live) (configProvider : String) (floor : Option Nat) (tokens : Nat)
    (dirLink fileLink outside : Bool) : Except Refusal Live := do
  requireIdle l
  if !serves l.sess.provider then throw .fixedWindow
  if configProvider != l.sess.provider then throw .otherProvider
  let s ← setContextWindow l.sess floor tokens
  saveWorkspace tokens dirLink fileLink outside
  return { l with sess := s }

/-- DR-059: saving a default is refused while the session runs a turn, for a runtime that serves
a fixed window, and for a session switched to another provider than the configured one. -/
@[dr_claim "DR-059.c6"]
theorem save_default_refusals (l : Live) (cp : String) (floor : Option Nat) (t : Nat)
    (a b c : Bool) :
    (l.running = true → bridgeSaveDefault l cp floor t a b c = .error .busy) ∧
    (l.running = false → serves l.sess.provider = false →
      bridgeSaveDefault l cp floor t a b c = .error .fixedWindow) ∧
    (l.running = false → serves l.sess.provider = true → cp ≠ l.sess.provider →
      bridgeSaveDefault l cp floor t a b c = .error .otherProvider) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; simp [bridgeSaveDefault, requireIdle, h, bind, Except.bind]
  · intro h hs
    simp [bridgeSaveDefault, requireIdle, h, hs, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]
  · intro h hs hp
    simp [bridgeSaveDefault, requireIdle, h, hs, hp, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw]

/-! ### DR-059: a YAML edit is kept only when it means the same -/

/-- `update_yaml_scalars`: `edited` is what the line editor (`set_scalars`) returned, `parse`
`yaml.safe_load`, `dump` `yaml.safe_dump`, `expected` the load-update result. The text written,
and whether the comments were kept. -/
@[py_mirror "logic.user_config.update_yaml_scalars"]
def updateYaml {Doc Text : Type} [DecidableEq Doc] (parse : Text → Option Doc) (dump : Doc → Text)
    (expected : Doc) (edited : Option Text) : Text × Bool :=
  match edited with
  | some t => if parse t = some expected then (t, true) else (dump expected, false)
  | none => (dump expected, false)

/-- DR-059: whatever the line editor does (including refusing), the file written parses to
exactly what a load, update and dump would have written; the edit is kept only if it does,
and otherwise the file is the `safe_dump` of that document. -/
@[dr_claim "DR-059.c7"]
theorem yaml_written_means_expected {Doc Text : Type} [DecidableEq Doc]
    (parse : Text → Option Doc) (dump : Doc → Text) (expected : Doc) (edited : Option Text)
    (roundtrip : parse (dump expected) = some expected) :
    parse (updateYaml parse dump expected edited).1 = some expected ∧
    ((updateYaml parse dump expected edited).2 = true →
      edited = some (updateYaml parse dump expected edited).1) ∧
    ((updateYaml parse dump expected edited).2 = false →
      (updateYaml parse dump expected edited).1 = dump expected) := by
  unfold updateYaml
  cases edited with
  | none => simp [roundtrip]
  | some t =>
    by_cases h : parse t = some expected
    · simp [h]
    · simp [h, roundtrip]

end AutoSE.Context.Window
