/-
The served window and the advice about it (DR-022, DR-034, DR-035):
`OllamaCatalog._loaded` / `_to_model_info` (`src/logic/inference/ollama.py`),
`advise_context`, `context_remedy`, `window_choices` (`src/logic/inference/context_advice.py`),
`_capability_warnings` (`src/logic/session.py`) and `_context_advisories`
(`src/logic/diagnostics.py`).

A `ModelInfo` is the fields these functions read. Counts are `Nat` (the catalog only produces
positive ints, through `_positive_int`). The GPU share `size_vram / size` is the exact pair
`(vram, size)`; "on the CPU" (`gpu < 0.999`) is `vram * 1000 < 999 * size`, which differs from
the float comparison only for a fraction within ~1e-18 of 0.999 (the tests draw sizes ≤ 10^6).
Text is abstracted to what decides it: a remedy is `yaml w`, `cmd provider w` or none, and a
choice's note is one of the six notes the code picks between.
-/
import AutoSEModel.Trace

namespace AutoSE.Context.Advice

/-- `ModelInfo`, the fields the window logic reads.
py_state logic.inference.catalog.ModelInfo: context_length=served, context_length_measured=measured, max_context_length=maximum, gpu_fraction=gpu, supports_tools=tools, name=-(the model's name; the window logic does not read it), parameter_size=-(shown to the person, not decided on), quantization=-(shown to the person, not decided on), size_bytes=-(shown to the person, not decided on), family=-(shown to the person, not decided on) -/
structure MInfo where
  served : Option Nat := none            -- `context_length`
  measured : Bool := false               -- `context_length_measured`
  maximum : Option Nat := none           -- `max_context_length`
  gpu : Option (Nat × Nat) := none       -- `gpu_fraction` as (in VRAM, size)
  tools : Option Bool := none            -- `supports_tools`
  deriving DecidableEq, Repr, Inhabited

/-- Python's `a or b` for an optional count: `a` when it is a positive number. -/
def orNat : Option Nat → Nat → Nat
  | some (n + 1), _ => n + 1
  | _, d => d

/-- Python truthiness of an optional count. -/
def truthy : Option Nat → Bool
  | some (_ + 1) => true
  | _ => false

/-! ### The served window (DR-022) and the GPU share (DR-034) -/

/-- `_positive_int` on an integer value. -/
@[py_mirror "logic.inference.ollama._positive_int"]
def positiveInt (v : Option Int) : Option Nat :=
  match v with
  | some i => if 0 < i then some i.toNat else none
  | none => none

def defaultServed : Nat := 4096   -- `OLLAMA_DEFAULT_SERVED_CONTEXT`

/-- One `/api/ps` entry, as `_loaded` keeps it: its served window and GPU share. `vram` is
`none` when `size_vram` is absent or not a number. -/
@[py_mirror "logic.inference.ollama.OllamaCatalog._loaded"]
def loadedEntry (length size : Option Int) (vram : Option Int) : Option (Nat × Option (Nat × Nat)) :=
  match positiveInt length with
  | none => none
  | some len =>
    some (len, match positiveInt size, vram with
      | some s, some v => some (min s v.toNat, s)    -- `min(1.0, max(0.0, vram / size))`
      | _, _ => none)

/-- `_to_model_info`: `maximum` is `details.context_length`, `observed` the model's entry in
`/api/ps` (or `none` when it is not loaded). -/
@[py_mirror "logic.inference.ollama.OllamaCatalog._to_model_info"]
def toModelInfo (rawMaximum : Option Int) (observed : Option (Nat × Option (Nat × Nat)))
    (tools : Option Bool := none) : MInfo :=
  let maximum := positiveInt rawMaximum
  let measured := observed.map (·.1)
  let assumed := match maximum with
    | some m => if m = 0 then defaultServed else min defaultServed m
    | none => defaultServed
  { served := some (orNat measured assumed), measured := measured.isSome, maximum,
    gpu := observed.bind (·.2), tools }

theorem positiveInt_pos {v : Option Int} {n : Nat} (h : positiveInt v = some n) : 0 < n := by
  unfold positiveInt at h
  cases v with
  | none => simp at h
  | some i =>
    by_cases hi : 0 < i
    · simp [hi] at h; omega
    · simp [hi] at h

/-- DR-022: a loaded model's served window is `/api/ps`'s, and is marked measured. -/
@[dr_claim "DR-022.c2"]
theorem served_from_ps (raw length size vram : Option Int) (o : Nat × Option (Nat × Nat))
    (h : loadedEntry length size vram = some o) :
    (toModelInfo raw (some o)).served = some o.1 ∧ (toModelInfo raw (some o)).measured = true := by
  unfold loadedEntry at h
  cases hl : positiveInt length with
  | none => rw [hl] at h; contradiction
  | some len =>
    rw [hl] at h
    simp only [Option.some.injEq] at h
    subst h
    have := positiveInt_pos hl
    cases len with
    | zero => omega
    | succ k => simp [toModelInfo, orNat]

/-- DR-022: otherwise the served window is `min(4096, max_context_length)` (4096 when the
maximum is unknown), marked as assumed. -/
@[dr_claim "DR-022.c3"]
theorem served_default (raw : Option Int) :
    (toModelInfo raw none).served =
      some (match positiveInt raw with | some m => min defaultServed m | none => defaultServed) ∧
    (toModelInfo raw none).measured = false := by
  cases hr : positiveInt raw with
  | none => simp [toModelInfo, hr, orNat]
  | some m =>
    have := positiveInt_pos hr
    have hm : m ≠ 0 := by omega
    have : min defaultServed m ≠ 0 := by unfold defaultServed; omega
    cases hmin : min defaultServed m with
    | zero => contradiction
    | succ k => simp [toModelInfo, hr, orNat, hm, hmin]

/-- DR-034: the GPU share is `size_vram / size` for a loaded model; unknown when `/api/ps` gives
no size or no numeric `size_vram`; and unknown for a cold model. -/
@[dr_claim "DR-034.c9"]
theorem gpu_fraction_source (len : Nat) (size vram : Nat) (raw : Option Int) (rest : Option Int)
    (hs : 0 < size) (hv : vram ≤ size) :
    loadedEntry (some (len + 1)) (some size) (some vram) = some (len + 1, some (vram, size)) ∧
    (∀ s, loadedEntry (some (len + 1)) s none = some (len + 1, none)) ∧
    loadedEntry (some (len + 1)) none rest = some (len + 1, none) ∧
    (toModelInfo raw none).gpu = none := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · simp [loadedEntry, positiveInt, hs]; omega
  · intro s; cases s <;> simp [loadedEntry, positiveInt] <;> split <;> rfl
  · simp [loadedEntry, positiveInt]

/-- `ModelInfo.is_context_capped`. -/
@[py_mirror "logic.inference.catalog.ModelInfo.is_context_capped"]
def isContextCapped (i : MInfo) : Bool :=
  match i.served, i.maximum with
  | some s, some m => decide (m > s)
  | _, _ => false

/-! ### Remedies and the verdict (DR-034, DR-035) -/

inductive Remedy where
  | none
  | yaml (w : Nat)                 -- `inference:\n  context_limit: {w}`
  | cmd (provider : String) (w : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- The providers `_REMEDIES` has a template for. -/
def templated : List String := ["ollama", "vllm", "llama-cpp", "lm-studio"]

@[py_mirror "logic.inference.context_advice.context_remedy"]
def contextRemedy (provider : String) (w : Nat) (adjustable : Bool) : Remedy :=
  if adjustable then .yaml w
  else if provider ∈ templated then .cmd provider w
  else .none

def Remedy.render : Remedy → String
  | .none => ""
  | .yaml w => s!"inference:\n  context_limit: {w}"
  | .cmd "ollama" w => s!"OLLAMA_CONTEXT_LENGTH={w} ollama serve"
  | .cmd "vllm" w => s!"vllm serve <model> --max-model-len {w}"
  | .cmd "llama-cpp" w => s!"llama-server -m <model.gguf> -c {w}"
  | .cmd "lm-studio" w => s!"set Context Length to {w} in the model's load settings"
  | .cmd _ _ => ""

inductive Level where
  | ok | info | warning | blocking
  deriving DecidableEq, Repr, Inhabited

/-- `ContextAdvice`, the parts a caller acts on.
py_state logic.inference.context_advice.ContextAdvice: served=-(advise_context's input, the model's served window, handed back), maximum=-(advise_context's input, the model's largest window, handed back), summary=-(one line of text for a status bar, written from the level and the numbers), detail=-(the reasoning behind the level, as text for whoever asks why) -/
structure Advice where
  level : Level
  recommended : Option Nat
  remedy : Remedy
  adjustable : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The keys `ContextAdvice.to_dict` writes, in order; each value is the attribute of that name. -/
@[py_mirror "logic.inference.context_advice.ContextAdvice.to_dict"]
def adviceDictKeys : List String :=
  ["level", "served", "maximum", "recommended", "summary", "detail", "remedy", "adjustable"]

/-- `ContextAdvice.needs_attention`. -/
@[py_mirror "logic.inference.context_advice.ContextAdvice.needs_attention"]
def Advice.needsAttention (a : Advice) : Bool := a.level == .warning || a.level == .blocking

def comfortableTokens : Nat := 32768   -- `COMFORTABLE_CONTEXT_TOKENS`

/-- `gpu < _FULLY_ON_GPU` (0.999). -/
def onCpu : Option (Nat × Nat) → Bool
  | some (v, s) => decide (v * 1000 < 999 * s)
  | none => false

/-- `not (maximum and maximum < min_usable)`: some window the model supports clears the floor. -/
def reachable (maximum : Option Nat) (minUsable : Nat) : Bool :=
  match maximum with
  | some (m + 1) => decide (minUsable ≤ m + 1)
  | _ => true

@[py_mirror "logic.inference.context_advice.advise_context"]
def advise (i : MInfo) (provider : String) (minUsable : Nat)
    (comfortable : Nat := comfortableTokens) (adjustable : Bool := false) : Advice :=
  match i.served with
  | none => ⟨.ok, none, .none, false⟩
  | some served =>
    let ceiling := orNat i.maximum (max served comfortable)
    if served < minUsable then
      -- #29: at least `min_usable`, and nothing when the model's maximum is below it.
      let target := max minUsable (min comfortable ceiling)
      if reachable i.maximum minUsable then
        ⟨.blocking, some target, contextRemedy provider target adjustable, adjustable⟩
      else ⟨.blocking, none, .none, adjustable⟩
    else if served < comfortable ∧ served < ceiling then
      ⟨.warning, some (min comfortable ceiling),
        contextRemedy provider (min comfortable ceiling) adjustable, adjustable⟩
    else
      let keep := if adjustable then contextRemedy provider served true else .none
      match i.maximum with
      | some m =>
        if served < m then
          if onCpu i.gpu then ⟨.info, none, keep, adjustable⟩
          else if i.gpu.isNone then ⟨.info, none, keep, adjustable⟩
          else
            let larger := min (served * 2) m
            ⟨.info, some larger,
              (if keep = .none then contextRemedy provider larger false else keep), adjustable⟩
        else ⟨.ok, none, keep, adjustable⟩
      | none => ⟨.ok, none, keep, adjustable⟩

/-- The `blocking` target (#29): at least `min_usable`, else `min(32k, model max)` (32k when the
maximum is unknown). -/
def blockingTarget (maximum : Option Nat) (mu : Nat) : Nat :=
  max mu (min comfortableTokens (orNat maximum comfortableTokens))

/-- DR-034, `blocking`: exactly when served < `min_usable`, recommending the blocking target with
its computed remedy, or (when the model's maximum is below `min_usable`) nothing. -/
@[dr_claim "DR-034.c1"]
theorem blocking_row (i : MInfo) (served : Nat) (p : String) (mu : Nat) (adj : Bool)
    (hs : i.served = some served) :
    ((advise i p mu comfortableTokens adj).level = .blocking ↔ served < mu) ∧
    (served < mu →
      (advise i p mu comfortableTokens adj).recommended =
        (if reachable i.maximum mu then some (blockingTarget i.maximum mu) else none) ∧
      (advise i p mu comfortableTokens adj).remedy =
        (if reachable i.maximum mu then contextRemedy p (blockingTarget i.maximum mu) adj
         else .none)) := by
  have hc : min comfortableTokens (orNat i.maximum (max served comfortableTokens)) =
      min comfortableTokens (orNat i.maximum comfortableTokens) := by
    cases hm : i.maximum with
    | none => simp [orNat]; omega
    | some m => cases m <;> simp [orNat] <;> omega
  unfold advise
  rw [hs]
  simp only
  refine ⟨?_, ?_⟩
  · by_cases h : served < mu
    · simp only [h, ite_true]; split <;> simp
    · simp only [h, ite_false]
      constructor
      · intro hl
        split at hl
        · simp at hl
        · split at hl <;> (try split at hl) <;> (try split at hl) <;> (try split at hl) <;>
            simp at hl
      · intro; contradiction
  · intro h
    simp only [h, ite_true, hc, blockingTarget]
    split <;> simp_all

/-- DR-034, `warning`: served at least `min_usable` but under 32k, and the model supports more:
recommend `min(32k, model max)`, a real increase. -/
@[dr_claim "DR-034.c2"]
theorem warning_row (i : MInfo) (served m : Nat) (p : String) (mu : Nat) (adj : Bool)
    (hs : i.served = some served) (hm : i.maximum = some m)
    (h1 : mu ≤ served) (h2 : served < comfortableTokens) (h3 : served < m) :
    (advise i p mu comfortableTokens adj).level = .warning ∧
    (advise i p mu comfortableTokens adj).recommended = some (min comfortableTokens m) ∧
    served < min comfortableTokens m := by
  have hm0 : orNat (some m) (max served comfortableTokens) = m := by
    cases m with
    | zero => omega
    | succ k => rfl
  unfold advise
  rw [hs, hm]
  simp only [hm0, Nat.not_lt.mpr h1, ite_false, h2, h3, and_self, ite_true]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (unfold comfortableTokens at *; omega)

/-- DR-034, `info` with the model partly on the CPU: keep the window. No raise is recommended
and the remedy is none, or (where AutoSE chooses the window, DR-035) the YAML that keeps
the current size. -/
@[dr_claim "DR-034.c3"]
theorem info_partly_on_cpu (i : MInfo) (served m : Nat) (p : String) (mu : Nat) (adj : Bool)
    (hs : i.served = some served) (hm : i.maximum = some m)
    (h1 : mu ≤ served) (h2 : comfortableTokens ≤ served) (h3 : served < m)
    (hcpu : onCpu i.gpu = true) :
    (advise i p mu comfortableTokens adj).level = .info ∧
    (advise i p mu comfortableTokens adj).recommended = none ∧
    (advise i p mu comfortableTokens adj).remedy = (if adj then .yaml served else .none) := by
  have hm0 : orNat (some m) (max served comfortableTokens) = m := by
    cases m with
    | zero => omega
    | succ k => rfl
  unfold advise
  rw [hs, hm]
  simp only [hm0, Nat.not_lt.mpr h1, ite_false, Nat.not_lt.mpr h2, false_and, h3, ite_true,
    hcpu]
  cases adj <;> simp [contextRemedy]

/-- DR-034, `info` with the model fully on the GPU: recommend double, capped at the maximum —
always more than the window in use. -/
@[dr_claim "DR-034.c4"]
theorem info_fully_on_gpu (i : MInfo) (served m v s : Nat) (p : String) (mu : Nat) (adj : Bool)
    (hs : i.served = some served) (hm : i.maximum = some m) (hg : i.gpu = some (v, s))
    (h1 : mu ≤ served) (h2 : comfortableTokens ≤ served) (h3 : served < m)
    (hgpu : 999 * s ≤ v * 1000) :
    (advise i p mu comfortableTokens adj).level = .info ∧
    (advise i p mu comfortableTokens adj).recommended = some (min (served * 2) m) ∧
    served < min (served * 2) m := by
  have hm0 : orNat (some m) (max served comfortableTokens) = m := by
    cases m with
    | zero => omega
    | succ k => rfl
  have hc : onCpu (some (v, s)) = false := by simp [onCpu]; omega
  unfold advise
  rw [hs, hm, hg]
  simp only [hm0, Nat.not_lt.mpr h1, ite_false, Nat.not_lt.mpr h2, false_and, h3, ite_true, hc,
    Option.isNone_some, Bool.false_eq_true]
  refine ⟨?_, ?_, ?_⟩ <;> first | trivial | rfl | (unfold comfortableTokens at *; omega)

/-- The window a remedy sets, if it sets one. -/
def Remedy.window : Remedy → Option Nat
  | .none => Option.none
  | .yaml w => some w
  | .cmd _ w => some w

/-- DR-034: "the remedy is computed, and never the value already in use". Whatever the model and
the floor, the recommended window is never the one served, and a `warning` or `blocking` remedy
never sets it. (At `ok` and `info`, where AutoSE chooses the window, DR-035's remedy is the YAML
that *keeps* the current size, deliberately; it is not a raise.) -/
@[dr_claim "DR-034.c6"]
theorem remedy_never_current (i : MInfo) (served : Nat) (p : String) (mu : Nat) (adj : Bool)
    (hs : i.served = some served) :
    (advise i p mu comfortableTokens adj).recommended ≠ some served ∧
    ((advise i p mu comfortableTokens adj).needsAttention = true →
      (advise i p mu comfortableTokens adj).remedy.window ≠ some served) := by
  have hr : ∀ w, (contextRemedy p w adj).window = some served → w = served := by
    intro w; unfold contextRemedy; split
    · simp [Remedy.window]
    · split <;> simp [Remedy.window]
  have hcm : ∀ m, served < m → orNat (some m) (max served comfortableTokens) = m := by
    intro m hm; cases m with
    | zero => omega
    | succ k => rfl
  have hcn : 0 < orNat i.maximum (max served comfortableTokens) := by
    cases i.maximum with
    | none => simp [orNat]; unfold comfortableTokens; omega
    | some m => cases m <;> simp [orNat] <;> unfold comfortableTokens <;> omega
  by_cases hb : served < mu
  · have hT : served < max mu (min comfortableTokens (orNat i.maximum (max served comfortableTokens))) := by
      omega
    by_cases hreach : reachable i.maximum mu = true
    · have ha : advise i p mu comfortableTokens adj =
          ⟨.blocking, some (max mu (min comfortableTokens (orNat i.maximum (max served comfortableTokens)))),
            contextRemedy p (max mu (min comfortableTokens (orNat i.maximum (max served comfortableTokens)))) adj,
            adj⟩ := by
        unfold advise; rw [hs]; simp only [hb, ite_true, hreach]
      rw [ha]
      refine ⟨?_, fun _ h => ?_⟩
      · simp only [ne_eq, Option.some.injEq]; omega
      · have := hr _ h; omega
    · have ha : advise i p mu comfortableTokens adj = ⟨.blocking, none, .none, adj⟩ := by
        unfold advise; rw [hs]; simp only [hb, ite_true, hreach]; rfl
      rw [ha]
      simp [Remedy.window]
  · by_cases hw : served < comfortableTokens ∧ served < orNat i.maximum (max served comfortableTokens)
    · have ha : advise i p mu comfortableTokens adj =
          ⟨.warning, some (min comfortableTokens (orNat i.maximum (max served comfortableTokens))),
            contextRemedy p (min comfortableTokens (orNat i.maximum (max served comfortableTokens))) adj,
            adj⟩ := by
        unfold advise; rw [hs]; simp only [hb, ite_false, hw, and_self, ite_true]
      rw [ha]
      refine ⟨?_, fun _ h => ?_⟩
      · simp only [ne_eq, Option.some.injEq]; omega
      · have := hr _ h; omega
    · have hlvl : (advise i p mu comfortableTokens adj).needsAttention = false := by
        unfold advise; rw [hs]; simp only [hb, ite_false, hw]
        split
        · split
          · split
            · rfl
            · split <;> rfl
          · rfl
        · rfl
      refine ⟨?_, fun h => by rw [hlvl] at h; contradiction⟩
      unfold advise; rw [hs]; simp only [hb, ite_false, hw]
      split
      · rename_i m hm
        split
        · rename_i hsm
          have := hcm m hsm
          rw [hm, this] at hw
          split
          · simp
          · split
            · simp
            · simp only [ne_eq, Option.some.injEq]
              unfold comfortableTokens at hw; omega
        · simp
      · simp

/-- DR-034, amended for #29: a `blocking` target is never below `min_usable`, the floor the run
is refused at, and so never the window in use. -/
@[dr_claim "DR-034.c11"]
theorem blocking_target_clears_floor (i : MInfo) (served w : Nat) (p : String) (mu : Nat)
    (adj : Bool) (hs : i.served = some served) (hb : served < mu)
    (hw : (advise i p mu comfortableTokens adj).recommended = some w) :
    w = blockingTarget i.maximum mu ∧ mu ≤ w ∧ served < w := by
  have ⟨_, h⟩ := blocking_row i served p mu adj hs
  have ⟨hrec, _⟩ := h hb
  rw [hrec] at hw
  split at hw
  · simp only [Option.some.injEq] at hw
    subst hw
    unfold blockingTarget
    omega
  · simp at hw

/-- DR-034, amended for #29: when the model's maximum is below `min_usable` there is no
recommendation and no remedy; otherwise there is a recommendation. -/
@[dr_claim "DR-034.c12"]
theorem blocking_unreachable_no_remedy (i : MInfo) (served : Nat) (p : String) (mu : Nat)
    (adj : Bool) (hs : i.served = some served) (hb : served < mu) :
    ((advise i p mu comfortableTokens adj).recommended = none ↔
      ∃ m, i.maximum = some m ∧ 0 < m ∧ m < mu) ∧
    ((advise i p mu comfortableTokens adj).recommended = none →
      (advise i p mu comfortableTokens adj).remedy = .none) := by
  have ⟨_, h⟩ := blocking_row i served p mu adj hs
  have ⟨hrec, hrem⟩ := h hb
  rw [hrec, hrem]
  unfold reachable
  cases hm : i.maximum with
  | none => simp
  | some m =>
    cases m with
    | zero => simp
    | succ k =>
      by_cases hk : mu ≤ k + 1
      · simp [hk]
      · simp [hk]; omega

/-- Before the fix (#29), untagged: the `blocking` target was `min(32k, model max)`. For a model
whose maximum is the 4,096 it is served at, below the 8,192 minimum, that is 4,096, the window
already served, and the remedy set it again. -/
theorem blocking_recommended_current_before_fix :
    min comfortableTokens (orNat (some 4096) (max 4096 comfortableTokens)) = 4096 := by decide

/-- The same input now: still `blocking`, with no recommendation and no remedy. -/
theorem blocking_witness_after_fix :
    advise { served := some 4096, measured := true, maximum := some 4096 } "ollama" 8192 =
      ⟨.blocking, none, .none, false⟩ ∧
    advise { served := some 4096, measured := true, maximum := some 4096 } "ollama" 8192
      comfortableTokens true =
      ⟨.blocking, none, .none, true⟩ := by decide

/-- DR-034: a runtime with no template gets the target size and no command. -/
@[dr_claim "DR-034.c7"]
theorem no_template_no_command (i : MInfo) (served : Nat) (p : String) (mu : Nat)
    (hp : p ∉ templated) (hs : i.served = some served) :
    (advise i p mu).remedy = .none ∧
    (served < mu → (advise i p mu).recommended =
      (if reachable i.maximum mu then some (blockingTarget i.maximum mu) else none)) := by
  have hr : ∀ w, contextRemedy p w false = .none := by
    intro w; simp [contextRemedy, hp]
  refine ⟨?_, fun h => ((blocking_row i served p mu false hs).2 h).1⟩
  unfold advise
  rw [hs]
  simp only [hr]
  split
  · split <;> rfl
  · split
    · rfl
    · split
      · split
        · split
          · rfl
          · split
            · rfl
            · simp
        · rfl
      · rfl

/-- DR-035: where AutoSE chooses the window, the remedy is AutoSE's own setting (YAML), never a
server command. -/
@[dr_claim "DR-035.c13"]
theorem adjustable_remedy_is_yaml (i : MInfo) (p : String) (mu : Nat) :
    (advise i p mu comfortableTokens true).remedy = .none ∨
    ∃ w, (advise i p mu comfortableTokens true).remedy = .yaml w := by
  unfold advise
  split
  · left; rfl
  · simp only [contextRemedy, ite_true]
    repeat' split
    all_goals first | (left; rfl) | (right; exact ⟨_, rfl⟩) | contradiction | (right; simp)

/-! ### Window choices (DR-035) -/

/-- `_POWERS_OF_TWO`: 2^0 … 2^63 (#30). -/
def powersOfTwo : List Nat := (List.range 64).map (2 ^ ·)
/-- `_PRESETS`, before #30. -/
def presets : List Nat := [8192, 16384, 32768, 65536, 131072, 262144]
def unknownMaximumCap : Nat := 131072

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: insertSorted x ys

inductive Note where
  | belowMinimum | belowDefault | minimum | tight | room | largerSpill | largerMayPush | largerMemory
  deriving DecidableEq, Repr, Inhabited

structure Choice where
  tokens : Nat
  note : Note
  current : Bool
  recommended : Bool
  deriving DecidableEq, Repr, Inhabited

/-- The window `window_choices` marks as suggested, and the verdict's target (#29). -/
def suggestedWindow (i : MInfo) (minUsable comfortable : Nat) : Nat :=
  max minUsable (min comfortable (orNat i.maximum unknownMaximumCap))

/-- `window_choices`, over the window sizes it may offer. `withFloor` and `withSuggested` add the
floor (#180) and the suggested window (#198); `floorNote` notes the floor's own row as the minimum
(#197), where before the notes were picked against `comfortable / 2` alone. -/
def windowChoicesFrom (sizes : List Nat) (i : MInfo) (minUsable : Nat)
    (comfortable : Nat := comfortableTokens) (lowest : Nat := minUsable)
    (withFloor : Bool := false) (withSuggested : Bool := false) (floorNote : Bool := false) :
    List Choice :=
  let ceiling := orNat i.maximum unknownMaximumCap
  let target := max minUsable (min comfortable ceiling)
  let larger := match i.gpu with
    | some g => if onCpu (some g) then Note.largerSpill else .largerMayPush
    | none => .largerMemory
  let base := sizes.filter (fun t => lowest ≤ t ∧ t ≤ ceiling)
  -- `{min_usable} if 0 < min_usable <= ceiling` (#180): the floor itself, when it is not a size.
  let base := if withFloor && decide (0 < minUsable ∧ minUsable ≤ ceiling)
    then insertSorted minUsable base else base
  -- `{suggested} if 0 < suggested <= ceiling` (#198).
  let base := if withSuggested && decide (0 < target ∧ target ≤ ceiling)
    then insertSorted target base else base
  let offered := match i.served with
    | some (n + 1) => insertSorted (n + 1) base
    | _ => base
  offered.map fun t =>
    { tokens := t
      note := if t < minUsable then .belowMinimum else if t < lowest then .belowDefault
        else if (if floorNote then t = lowest else t < comfortable / 2) then .minimum
        else if t < comfortable then .tight else if t = comfortable then .room else larger
      current := i.served == some t
      recommended := t == target }

/-- Before #122, `window_choices` picked each note against `comfortable // 2` only. -/
def windowChoicesBefore (i : MInfo) (minUsable : Nat) (comfortable : Nat := comfortableTokens) :
    List Choice :=
  let ceiling := orNat i.maximum unknownMaximumCap
  let larger := match i.gpu with
    | some g => if onCpu (some g) then Note.largerSpill else .largerMayPush
    | none => .largerMemory
  let base := presets.filter (fun t => minUsable ≤ t ∧ t ≤ ceiling)
  let offered := match i.served with
    | some (n + 1) => insertSorted (n + 1) base
    | _ => base
  offered.map fun t =>
    { tokens := t
      note := if t < comfortable / 2 then .minimum else if t < comfortable then .tight
        else if t = comfortable then .room else larger
      current := i.served == some t
      recommended := t == max minUsable (min comfortable ceiling) }

/-- The keys `WindowChoice.to_dict` writes, in order; each value is the attribute of that name. -/
@[py_mirror "logic.inference.context_advice.WindowChoice.to_dict"]
def choiceDictKeys : List String := ["tokens", "note", "current", "recommended"]

@[py_mirror "logic.inference.context_advice.window_choices"]
def windowChoices (i : MInfo) (minUsable : Nat) (comfortable : Nat := comfortableTokens)
    (lowest : Option Nat := none) : List Choice :=
  windowChoicesFrom powersOfTwo i minUsable comfortable (lowest.getD minUsable) true true true

/-- `window_choices` between #180 and #197/#198: the floor offered, but not the suggested window,
and the notes picked against `comfortable / 2`. -/
def windowChoices180 (i : MInfo) (minUsable : Nat) (comfortable : Nat := comfortableTokens)
    (lowest : Option Nat := none) : List Choice :=
  windowChoicesFrom powersOfTwo i minUsable comfortable (lowest.getD minUsable) true

/-- `window_choices` before #30: only the six presets (with #122's notes). -/
def windowChoicesPresets (i : MInfo) (minUsable : Nat) (comfortable : Nat := comfortableTokens) :
    List Choice :=
  windowChoicesFrom presets i minUsable comfortable

theorem mem_insertSorted (x y : Nat) : ∀ l : List Nat, x ∈ insertSorted y l ↔ x = y ∨ x ∈ l
  | [] => by simp [insertSorted]
  | z :: zs => by
    unfold insertSorted
    split
    · simp
    · split
      · rename_i h; subst h; simp
      · simp only [List.mem_cons, mem_insertSorted x y zs]; exact or_left_comm

theorem mem_insertIf (p : Prop) [Decidable p] (x t : Nat) (l : List Nat) :
    t ∈ (if p then insertSorted x l else l) ↔ (p ∧ t = x) ∨ t ∈ l := by
  by_cases h : p <;> simp [h, mem_insertSorted]

theorem windowChoicesFrom_tokens (sizes : List Nat) (i : MInfo) (m c lo t : Nat)
    (wf ws fn : Bool) :
    t ∈ (windowChoicesFrom sizes i m c lo wf ws fn).map (·.tokens) ↔
      (t ∈ sizes ∧ lo ≤ t ∧ t ≤ orNat i.maximum unknownMaximumCap) ∨
      (wf = true ∧ t = m ∧ 0 < m ∧ m ≤ orNat i.maximum unknownMaximumCap) ∨
      (ws = true ∧ t = max m (min c (orNat i.maximum unknownMaximumCap)) ∧ 0 < t ∧
        t ≤ orNat i.maximum unknownMaximumCap) ∨
      (i.served = some t ∧ 0 < t) := by
  unfold windowChoicesFrom
  simp only [List.map_map, Function.comp_def, List.map_id', Bool.and_eq_true]
  cases hs : i.served with
  | none =>
    simp only [mem_insertIf, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro (⟨⟨h1, h2⟩, rfl⟩ | (⟨⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))
      · exact Or.inr (Or.inl ⟨h1, rfl, h2⟩)
      · exact Or.inl ⟨h1, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h, _⟩)
      · exact Or.inr (Or.inr ⟨h1, h2⟩)
      · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, rfl⟩)
      · exact Or.inl ⟨⟨h1, h2⟩, rfl⟩
      · cases h
  | some n =>
    cases n with
    | zero =>
      simp only [mem_insertIf, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro (⟨⟨h1, h2⟩, rfl⟩ | (⟨⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))
        · exact Or.inr (Or.inl ⟨h1, rfl, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h, h'⟩)
        · exact Or.inr (Or.inr ⟨h1, h2⟩)
        · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, rfl⟩)
        · exact Or.inl ⟨⟨h1, h2⟩, rfl⟩
        · simp at h; omega
    | succ n =>
      simp only [mem_insertSorted, mem_insertIf, List.mem_filter, decide_eq_true_eq,
        Option.some.injEq]
      constructor
      · rintro (rfl | ⟨⟨h1, h2⟩, rfl⟩ | (⟨⟨h1, h2⟩, rfl⟩ | ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, by omega⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h1, rfl, h2⟩))
        · exact Or.inr (Or.inl ⟨h1, rfl, h2⟩)
        · exact Or.inl ⟨h1, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨h1, rfl, h2⟩ | ⟨rfl, _⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨⟨h1, h2⟩, rfl⟩))
        · exact Or.inr (Or.inl ⟨⟨h1, h2⟩, rfl⟩)
        · exact Or.inl rfl

theorem mem_powersOfTwo (t : Nat) (ht : t < 2 ^ 64) : t ∈ powersOfTwo ↔ ∃ k, t = 2 ^ k := by
  simp only [powersOfTwo, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    refine ⟨k, ?_, rfl⟩
    exact Classical.byContradiction fun hk => by
      have : 2 ^ 64 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- For a model with a published maximum, the windows offered are exactly every power of two from
the floor up to the maximum, the floor itself, the suggested window, and the window in use. -/
theorem choices_are_the_powers_of_two_the_floor_and_the_suggested (i : MInfo) (m M t : Nat)
    (hM : i.maximum = some (M + 1)) (ht : t < 2 ^ 64) :
    t ∈ (windowChoices i m).map (·.tokens) ↔
      ((∃ k, t = 2 ^ k) ∧ m ≤ t ∧ t ≤ M + 1) ∨ (t = m ∧ 0 < m ∧ m ≤ M + 1) ∨
        (t = max m (min comfortableTokens (M + 1)) ∧ 0 < t ∧ t ≤ M + 1) ∨
        (i.served = some t ∧ 0 < t) := by
  unfold windowChoices
  rw [windowChoicesFrom_tokens]
  simp only [hM, orNat, Option.getD_none, true_and]
  rw [mem_powersOfTwo t ht]

/-- Every choice is marked suggested exactly when it is the suggested window. -/
theorem recommended_iff (sizes : List Nat) (i : MInfo) (m c lo : Nat) (wf ws fn : Bool) :
    ∀ ch ∈ windowChoicesFrom sizes i m c lo wf ws fn,
      ch.recommended = (ch.tokens == max m (min c (orNat i.maximum unknownMaximumCap))) := by
  intro ch hch
  simp only [windowChoicesFrom, List.mem_map] at hch
  obtain ⟨t, _, rfl⟩ := hch
  rfl

/-- DR-035, amended for #180 and #198: `window_choices()` offers "every power of two from the
floor up to the model's maximum, plus the floor itself and the suggested window when they are not
one, so whenever the model publishes a maximum at or above the floor, the window the panel marks
as suggested is one of its rows". For a model with a published maximum: the offered windows are exactly those and the window in use, and, whenever the
floor is within the maximum, one row is the suggested window and is marked suggested (with a
20,000 maximum, 20,000, #198). -/
@[dr_claim "DR-035.c16"]
theorem suggested_is_always_a_row (i : MInfo) (m M t : Nat) (hM : i.maximum = some (M + 1))
    (ht : t < 2 ^ 64) :
    (t ∈ (windowChoices i m).map (·.tokens) ↔
      ((∃ k, t = 2 ^ k) ∧ m ≤ t ∧ t ≤ M + 1) ∨ (t = m ∧ 0 < m ∧ m ≤ M + 1) ∨
        (t = max m (min comfortableTokens (M + 1)) ∧ 0 < t ∧ t ≤ M + 1) ∨
        (i.served = some t ∧ 0 < t)) ∧
    (m ≤ M + 1 → ∃ c ∈ windowChoices i m,
      c.tokens = max m (min comfortableTokens (M + 1)) ∧ c.recommended = true) := by
  refine ⟨choices_are_the_powers_of_two_the_floor_and_the_suggested i m M t hM ht, fun hm => ?_⟩
  have hmin : min comfortableTokens (M + 1) ≤ M + 1 := Nat.min_le_right _ _
  have hpos : 0 < min comfortableTokens (M + 1) := by simp [comfortableTokens]; omega
  have hmem : max m (min comfortableTokens (M + 1)) ∈ (windowChoices i m).map (·.tokens) := by
    unfold windowChoices
    rw [windowChoicesFrom_tokens]
    simp only [hM, orNat, Option.getD_none, true_and]
    exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
  obtain ⟨c, hc, htok⟩ := List.mem_map.mp hmem
  refine ⟨c, hc, htok, ?_⟩
  have := recommended_iff _ _ _ _ _ _ _ _ c hc
  simp only [hM, orNat] at this
  rw [this, htok]; simp

/-- DR-035.c11: `window_choices()` offers "the powers of two from AutoSE's minimum to the model's
maximum": for a model with a published maximum, every power of two from the floor to the maximum
is offered (#30); since #180 the floor itself is offered too when it is not one (c16). -/
@[dr_claim "DR-035.c11"]
theorem choices_are_the_powers_of_two (i : MInfo) (m M k : Nat) (hM : i.maximum = some (M + 1))
    (hk : k < 64) (h1 : m ≤ 2 ^ k) (h2 : 2 ^ k ≤ M + 1) :
    2 ^ k ∈ (windowChoices i m).map (·.tokens) := by
  have : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  exact (choices_are_the_powers_of_two_the_floor_and_the_suggested i m M (2 ^ k) hM this).mpr
    (Or.inl ⟨⟨k, rfl⟩, h1, h2⟩)

/-- DR-035, amended for #180: with the floor off (0), the choices start at AutoSE's default
minimum (`lowest`, 8,192, `MIN_USABLE_CONTEXT_TOKENS`): every one offered is a power of two from
there, the suggested window (#198: the comfortable window, or a smaller maximum), or the window in
use. None is noted as below the minimum (too small to work in); a window below 8,192 (only the
window in use, or a maximum below it, can be) is noted as below the default minimum instead.
DR-035.c19 (refining c17) is proved over the panel's call in `Facts.floor_off_panel`. -/
theorem floor_off_choices (i : MInfo) (M t : Nat) (hM : i.maximum = some (M + 1))
    (ht : t < 2 ^ 64) :
    (t ∈ (windowChoices i 0 comfortableTokens (some 8192)).map (·.tokens) ↔
      ((∃ k, t = 2 ^ k) ∧ 8192 ≤ t ∧ t ≤ M + 1) ∨ (t = min comfortableTokens (M + 1)) ∨
        (i.served = some t ∧ 0 < t)) ∧
    ∀ c ∈ windowChoices i 0 comfortableTokens (some 8192),
      c.note ≠ .belowMinimum ∧ (c.note = .belowDefault ↔ c.tokens < 8192) := by
  refine ⟨?_, fun c hc => ?_⟩
  · unfold windowChoices
    rw [windowChoicesFrom_tokens]
    simp only [hM, orNat, Option.getD_some, Nat.lt_irrefl, false_and, and_false, false_or,
      Nat.zero_max, true_and]
    rw [mem_powersOfTwo t ht]
    have : 0 < min comfortableTokens (M + 1) := by simp [comfortableTokens]; omega
    have : min comfortableTokens (M + 1) ≤ M + 1 := Nat.min_le_right _ _
    constructor
    · rintro (h | ⟨h, _⟩ | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (h | h | h)
      · exact Or.inl h
      · subst h; exact Or.inr (Or.inl ⟨rfl, by omega, by omega⟩)
      · exact Or.inr (Or.inr h)
  · simp only [windowChoices, windowChoicesFrom, List.mem_map] at hc
    obtain ⟨t, _, rfl⟩ := hc
    by_cases h1 : t < 8192
    · simp [h1]
    · by_cases h2 : t = 8192
      · subst h2; simp
      · simp only [Option.getD_some, Nat.not_lt_zero, ite_false, h1, h2, ite_true]
        split <;> (try split) <;> (try split) <;> (try split) <;> simp

/-- #197 before (between #180 and the fix): a floor of 65,536 on a model served at 32,768 of
131,072 is offered and suggested, but noted "more room for long runs", like 131,072: the notes
were picked against `comfortable / 2` alone. Kept as the record of the finding. -/
theorem floor_noted_more_room_before :
    ((windowChoices180 { served := some 32768, measured := true, maximum := some 131072 }
        65536).map fun c => (c.tokens, c.note, c.recommended)) =
      [(32768, .belowMinimum, false), (65536, .largerMemory, true),
        (131072, .largerMemory, false)] := by decide +kernel

/-- The same input after #197: the floor's row is the minimum. -/
example :
    ((windowChoices { served := some 32768, measured := true, maximum := some 131072 }
        65536).map fun c => (c.tokens, c.note, c.recommended)) =
      [(32768, .belowMinimum, false), (65536, .minimum, true),
        (131072, .largerMemory, false)] := by decide +kernel

/-- #198 before: a model with a 20,000 maximum served at 8,192, default floor. The verdict and the
mark suggest 20,000, but it is not offered, so no row is marked suggested. Kept as the record. -/
theorem suggested_not_offered_before :
    ((windowChoices180 { served := some 8192, measured := true, maximum := some 20000 }
        8192).map fun c => (c.tokens, c.recommended)) = [(8192, false), (16384, false)] := by
  decide +kernel

/-- The same input after #198: 20,000 is offered and marked suggested. -/
example :
    ((windowChoices { served := some 8192, measured := true, maximum := some 20000 }
        8192).map fun c => (c.tokens, c.note, c.recommended)) =
      [(8192, .minimum, false), (16384, .tight, false), (20000, .tight, true)] := by
  decide +kernel

/-- The #180 floor-choice case: with the floor at 50,000 on a model served at 32,768 of 131,072,
the floor is offered and suggested. -/
example :
    ((windowChoices { served := some 32768, measured := true, maximum := some 131072 } 50000).map
        fun c => (c.tokens, c.recommended)) =
      [(32768, false), (50000, true), (65536, false), (131072, false)] := by decide +kernel

/-- The same model as the finding below: 524,288 is now offered. -/
example :
    (windowChoices { served := some 32768, measured := true, maximum := some 524288 } 8192).map
        (·.tokens) = [8192, 16384, 32768, 65536, 131072, 262144, 524288] := by decide +kernel

/-- Before #30, DR-035.c11 did not hold: for a model whose maximum is 2^19 (524,288) the offer
stopped at 262,144, where the presets end, so 524,288 was never offered. Kept as the record of
the finding; no longer tagged. -/
theorem choices_stop_at_262144_before :
    (windowChoicesPresets { served := some 32768, measured := true, maximum := some 524288 }
        8192).map (·.tokens) = [8192, 16384, 32768, 65536, 131072, 262144] ∧
    8192 ≤ 2 ^ 19 ∧ 2 ^ 19 ≤ 524288 := by decide

/-! ### Which verdicts become standing warnings (DR-034) -/

inductive Warn where
  | noTools
  | window (a : Advice)        -- the `warning`-level advice line
  | tooSmall (a : Advice)      -- the below-minimum line, carrying the advice whose remedy it quotes
  deriving DecidableEq, Repr

def minUsableTokens : Nat := 8192   -- `MIN_USABLE_CONTEXT_TOKENS`

@[py_mirror "logic.session._capability_warnings"]
def capabilityWarnings (info : Option MInfo) (provider : String) (serves : Bool)
    (floor : Nat) : List Warn :=
  match info with
  | none => []
  | some i =>
    let a := advise i provider floor comfortableTokens serves
    (if i.tools == some false then [Warn.noTools] else []) ++
    (if a.level == .warning then [Warn.window a] else []) ++
    (match i.served with
      | some (n + 1) => if n + 1 < floor then [Warn.tooSmall a] else []
      | _ => [])

/-- `--doctor`'s window advisories, per runtime `(provider, serves_requested_window, models)`:
each advisory with the advice of every model it reports. -/
@[py_mirror "logic.diagnostics._context_advisories"]
def doctorAdvisories (runtimes : List (String × Bool × List MInfo))
    (floor : Nat) : List (List Advice) :=
  runtimes.flatMap fun (p, serves, models) =>
    if serves then [] else
    let small := models.filter fun m => match m.served with
      | some (n + 1) => n + 1 < floor
      | _ => false
    let hurting := (models.filter fun m => match m.served with
      | some (n + 1) => floor ≤ n + 1
      | _ => false).filter fun m => (advise m p floor).level == .warning
    (if small.isEmpty then [] else [small.map fun m => advise m p floor]) ++
    (if hurting.isEmpty then [] else [hurting.map fun m => advise m p floor])

theorem tooSmall_blocks (i : MInfo) (n : Nat) (p : String) (adj : Bool) (floor : Nat)
    (hs : i.served = some (n + 1)) (h : n + 1 < floor) :
    (advise i p floor comfortableTokens adj).level = .blocking := by
  unfold advise; rw [hs]; simp only [h, ite_true]; split <;> rfl

/-- DR-034: the terminal's pre-flight warnings and `--doctor`'s advisories report a window only
at `warning` or `blocking`. -/
@[dr_claim "DR-034.c8"]
theorem only_attention_is_reported (info : Option MInfo) (p : String) (serves : Bool)
    (runtimes : List (String × Bool × List MInfo)) (floor : Nat) :
    (∀ w ∈ capabilityWarnings info p serves floor, ∀ a, (w = .window a ∨ w = .tooSmall a) →
      a.needsAttention = true) ∧
    (∀ adv ∈ doctorAdvisories runtimes floor, ∀ a ∈ adv, a.needsAttention = true) := by
  constructor
  · intro w hw a ha
    cases info with
    | none => simp [capabilityWarnings] at hw
    | some i =>
      simp only [capabilityWarnings, List.mem_append] at hw
      rcases hw with (hw | hw) | hw
      · split at hw <;> simp_all
      · split at hw
        · rename_i hl
          simp at hw; subst hw
          rcases ha with ha | ha
          · cases ha; simp [Advice.needsAttention]; exact Or.inl (by simpa using hl)
          · cases ha
        · simp at hw
      · split at hw
        · rename_i n hs
          split at hw
          · rename_i hlt
            simp at hw; subst hw
            rcases ha with ha | ha
            · cases ha
            · cases ha
              simp [Advice.needsAttention, tooSmall_blocks i n p serves floor hs hlt]
          · simp at hw
        · simp at hw
  · intro adv hadv a ha
    simp only [doctorAdvisories, List.mem_flatMap] at hadv
    obtain ⟨⟨p', serves', models⟩, _, hadv⟩ := hadv
    simp only at hadv
    split at hadv
    · simp at hadv
    · simp only [List.mem_append] at hadv
      rcases hadv with hadv | hadv
      · split at hadv
        · simp at hadv
        · simp only [List.mem_singleton] at hadv; subst hadv
          simp only [List.mem_map, List.mem_filter] at ha
          obtain ⟨m, ⟨_, hm⟩, rfl⟩ := ha
          split at hm
          · rename_i n hs
            simp [Advice.needsAttention, tooSmall_blocks m n p' false floor hs (by simpa using hm)]
          · simp at hm
      · split at hadv
        · simp at hadv
        · simp only [List.mem_singleton] at hadv; subst hadv
          simp only [List.mem_map, List.mem_filter] at ha
          obtain ⟨m, ⟨_, hm⟩, rfl⟩ := ha
          simp [Advice.needsAttention]; exact Or.inl (by simpa using hm)

/-- Before #60: DR-022 said "When `max_context_length` exceeds `context_length`, session setup
emits a warning naming both numbers and quoting `OLLAMA_CONTEXT_LENGTH=32768 ollama serve`."
Since DR-034 a 32,768-token window on a 262,144-token Ollama model gives no warning at all, and
since DR-035 an Ollama remedy is never that command. Kept as the record of the finding. -/
theorem capped_window_no_warning_before :
    isContextCapped { served := some 32768, maximum := some 262144 } = true ∧
    capabilityWarnings (some { served := some 32768, maximum := some 262144 }) "ollama" true
      minUsableTokens = [] ∧
    capabilityWarnings (some { served := some 16384, maximum := some 262144 }) "ollama" true
      minUsableTokens =
      [.window ⟨.warning, some 32768, .yaml 32768, true⟩] := by decide

/-- DR-022 (amended, #60): setup warns when the window is too small for AutoSE, and a window
capped on purpose that clears the bar gets no warning. A 32,768-token cap on a 262,144-token
Ollama model: no warning. 16,384 tokens: DR-034's `warning`, with AutoSE's own setting as the
remedy (`inference.context_limit`, adjustable from the CTX panel). 4,096 tokens, below AutoSE's
minimum: the below-minimum warning. A runtime that does not serve the window it is asked for is
given its own setting instead. -/
@[dr_claim "DR-022.c4"]
theorem too_small_window_warns :
    capabilityWarnings (some { served := some 32768, maximum := some 262144 }) "ollama" true
      minUsableTokens = [] ∧
    capabilityWarnings (some { served := some 16384, maximum := some 262144 }) "ollama" true
      minUsableTokens = [.window ⟨.warning, some 32768, .yaml 32768, true⟩] ∧
    (capabilityWarnings (some { served := some 4096, maximum := some 262144 }) "ollama" true
      minUsableTokens).any
      (fun w => match w with | .tooSmall _ => true | _ => false) = true := by decide

/-- The #122 witness, before the fix, untagged: a model served at 4,096 with an 8,192 floor is
offered its own window (it is in use), noted as the minimum: the note was chosen against
`comfortable / 2`, never against `min_usable`, so a window below the floor read as the floor. -/
theorem below_minimum_labelled_minimum_before :
    (windowChoicesBefore { served := some 4096, measured := true, maximum := some 4096 } 8192).map
        (fun c => (c.tokens, c.note, c.current)) = [(4096, .minimum, true)] ∧
    4096 < minUsableTokens := by decide

/-- The same input, after the fix: the window in use is noted as below the minimum. -/
theorem below_minimum_noted_after :
    (windowChoices { served := some 4096, measured := true, maximum := some 4096 } 8192).map
        (fun c => (c.tokens, c.note, c.current)) = [(4096, .belowMinimum, true)] := by decide

/-- DR-035: each offered window has "a note about what it means here: the minimum, tight, room
for every stage, or more room at a cost that depends on whether the model already spills to the
CPU". Each note says where the window stands: below the floor (only the window in use can be,
#122), the minimum (the floor's own row, whatever its size, #197), tight (above the floor, under
the comfortable window), room (exactly it, above the floor), or more room, at the cost the GPU
share decides. -/
@[dr_claim "DR-035.c14"]
theorem notes_say_what_the_window_means (i : MInfo) (mu : Nat) :
    ∀ c ∈ windowChoices i mu,
      (c.note = .belowMinimum ↔ c.tokens < mu) ∧
      (c.note = .minimum ↔ c.tokens = mu) ∧
      (c.note = .tight ↔ mu < c.tokens ∧ c.tokens < comfortableTokens) ∧
      (c.note = .room ↔ mu < c.tokens ∧ c.tokens = comfortableTokens) ∧
      (c.note = .largerSpill ↔ mu < c.tokens ∧ comfortableTokens < c.tokens ∧
        ∃ g, i.gpu = some g ∧ onCpu (some g) = true) := by
  intro c hc
  simp only [windowChoices, windowChoicesFrom, List.mem_map, Option.getD_none] at hc
  obtain ⟨t, _, rfl⟩ := hc
  by_cases h1 : t < mu
  · simp [h1]; omega
  · by_cases h2 : t = mu
    · subst h2; simp
    · have h2' : mu < t := by omega
      by_cases h3 : t < comfortableTokens
      · simp [h1, h2, h3, h2']; omega
      · by_cases h4 : t = comfortableTokens
        · subst h4; simp [h1, h2, h2']
        · have h5 : comfortableTokens < t := by omega
          cases hg : i.gpu with
          | none => simp [h1, h2, h3, h4, h2']
          | some g =>
            by_cases hc : onCpu (some g) = true
            · simp [h1, h2, h3, h4, hc, h2']; omega
            · simp [h1, h2, h3, h4, hc, h2']

/-- The "more room" notes, whatever the GPU share. -/
def Note.isLarger : Note → Bool
  | .largerSpill | .largerMayPush | .largerMemory => true
  | _ => false

/-- With the floor's note (#197), each row at or above `lowest` is noted against `lowest` and the
comfortable window: the minimum at `lowest` itself, then tight, room, or more room. -/
theorem notes_from_the_start (sizes : List Nat) (i : MInfo) (m c lo : Nat) (wf ws : Bool)
    (hml : m ≤ lo) :
    ∀ ch ∈ windowChoicesFrom sizes i m c lo wf ws true,
      (ch.note = .minimum ↔ ch.tokens = lo) ∧
      (ch.note = .tight ↔ lo < ch.tokens ∧ ch.tokens < c) ∧
      (ch.note = .room ↔ lo < ch.tokens ∧ ch.tokens = c) ∧
      (ch.note.isLarger = true ↔ lo < ch.tokens ∧ c < ch.tokens) := by
  intro ch hch
  simp only [windowChoicesFrom, List.mem_map] at hch
  obtain ⟨t, _, rfl⟩ := hch
  by_cases h1 : t < lo
  · by_cases h0 : t < m
    · simp [h0, Note.isLarger]; omega
    · simp [h0, h1, Note.isLarger]; omega
  · have h0 : ¬ t < m := by omega
    by_cases h2 : t = lo
    · subst h2; simp [h0, hml, Note.isLarger]
    · have h2' : lo < t := by omega
      by_cases h3 : t < c
      · simp [h0, h1, h2, h3, h2', Note.isLarger]; omega
      · by_cases h4 : t = c
        · subst h4; simp [h0, h1, h2, h2', Note.isLarger]
        · have h5 : c < t := by omega
          simp only [h0, h1, h2, h3, h4, ite_false, if_true]
          split <;> (try split) <;> simp [Note.isLarger, h2', h5, h2, h4] <;> omega

/-- DR-035, amended for #197: "The floor's own row (with the floor off, the default minimum's) is
noted as AutoSE's minimum, whatever its size; a window above it is tight, room for every stage, or
more room, against the comfortable 32k." With a floor `mu`, and with the floor off and the list
starting at the default minimum `lo`: the minimum is that row's, tight is above it and under
32,768, room is 32,768 above it, and more room (at whatever cost) is above both. -/
@[dr_claim "DR-035.c18"]
theorem floor_row_is_the_minimum (i : MInfo) (mu lo : Nat) :
    (∀ c ∈ windowChoices i mu,
      (c.note = .minimum ↔ c.tokens = mu) ∧
      (c.note = .tight ↔ mu < c.tokens ∧ c.tokens < comfortableTokens) ∧
      (c.note = .room ↔ mu < c.tokens ∧ c.tokens = comfortableTokens) ∧
      (c.note.isLarger = true ↔ mu < c.tokens ∧ comfortableTokens < c.tokens)) ∧
    (∀ c ∈ windowChoices i 0 comfortableTokens (some lo),
      (c.note = .minimum ↔ c.tokens = lo) ∧
      (c.note = .tight ↔ lo < c.tokens ∧ c.tokens < comfortableTokens) ∧
      (c.note = .room ↔ lo < c.tokens ∧ c.tokens = comfortableTokens) ∧
      (c.note.isLarger = true ↔ lo < c.tokens ∧ comfortableTokens < c.tokens)) :=
  ⟨fun c hc => notes_from_the_start _ i mu comfortableTokens mu true true (Nat.le_refl _) c hc,
   fun c hc => notes_from_the_start _ i 0 comfortableTokens lo true true (Nat.zero_le _) c hc⟩

theorem mem_insertSorted_self (x : Nat) : ∀ l : List Nat, x ∈ insertSorted x l
  | [] => by simp [insertSorted]
  | y :: ys => by
    unfold insertSorted
    split
    · exact List.mem_cons_self
    · split
      · rename_i h; subst h; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_insertSorted_self x ys)

/-- DR-035, amended for #122: the window in use is offered even below the minimum, noted as below
it, and "AutoSE's minimum" is never the note of a window below the minimum. -/
@[dr_claim "DR-035.c15"]
theorem below_minimum_offered_and_noted (i : MInfo) (mu n : Nat) (hs : i.served = some n)
    (hn : 0 < n) :
    (∃ c ∈ windowChoices i mu, c.tokens = n ∧ c.current = true) ∧
      ∀ c ∈ windowChoices i mu, c.tokens < mu → c.note = .belowMinimum ∧ c.note ≠ .minimum := by
  refine ⟨?_, fun c hc hlt => ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    refine ⟨_, List.mem_map.mpr ⟨m + 1, ?_, rfl⟩, rfl, by simp [hs]⟩
    simp only [windowChoices, windowChoicesFrom, hs]
    exact mem_insertSorted_self _ _
  · have := (notes_say_what_the_window_means i mu c hc).1.mpr hlt
    exact ⟨this, by rw [this]; decide⟩

end AutoSE.Context.Advice
