/-
DR-021, as amended 2026-12-17: the `settings:` section (`logic.settings`).

`setting` reads one setting, `checkSetting` decides whether a value may stand in the file, and
`readSettings` decides which values the workspace's own file may set. A setting's value is
abstract in `readSettings` (any type with equality); in `checkSetting` a number is kept in
hundredths, which is exact for every bound the table uses (0, 0.01, 1).
-/
import AutoSEModel.Trace

namespace AutoSE.Providers.Settings

/-- `setting(key, default, given)`: the caller's own value, else the value a config file set,
else the default. -/
@[py_mirror "logic.settings.setting"]
def setting {V : Type} (values : List (String × V)) (key : String) (default : V)
    (given : Option V) : V :=
  match given with
  | some g => g
  | none => (values.lookup key).getD default

/-- "Each keeps its default, so a config file that does not name one behaves as before."
(DR-021.c12) -/
@[dr_claim "DR-021.c12"]
theorem unset_setting_is_its_default {V : Type} (values : List (String × V)) (key : String)
    (default : V) (h : values.lookup key = none) : setting values key default none = default := by
  simp [setting, h]

/-- A setting's kind, from the type of its default. -/
inductive Kind | int | float | str
  deriving DecidableEq, Repr

/-- What the table says of a setting that `check_setting` reads. -/
structure Spec where
  kind : Kind
  /-- The smallest number accepted, in hundredths. -/
  minimum : Int
  fraction : Bool
  deriving DecidableEq, Repr

/-- A value as written in the file: a number (in hundredths, whether Python holds it as an int,
whether it is whole, whether it is finite), a string (whether it is blank after trimming, whether
it holds a character that is not printable ASCII), a boolean, or anything else. -/
inductive Val
  | num (hundredths : Int) (isInt : Bool) (whole : Bool) (finite : Bool)
  | str (blank : Bool) (notAscii : Bool)
  | bool
  | other
  deriving DecidableEq, Repr

/-- Why a value is refused, in the order `check_setting` tests. -/
inductive Refusal | unknown | notText | notOneLine | notNumber | tooLarge | notWhole | notFinite
  | belowMinimum | aboveOne
  deriving DecidableEq, Repr

/-- `LARGEST` (2⁵³), in hundredths. -/
def largest : Int := 2 ^ 53 * 100

@[py_mirror "logic.settings.check_setting"]
def checkSetting (specs : List (String × Spec)) (key : String) (v : Val) : Option Refusal :=
  match specs.lookup key with
  | none => some .unknown
  | some spec =>
    if spec.kind = .str then
      match v with
      | .str blank notAscii =>
        if blank then some .notText else if notAscii then some .notOneLine else none
      | _ => some .notText
    else
      match v with
      | .num h isInt whole finite =>
        if isInt ∧ (h > largest ∨ h < -largest) then some .tooLarge
        else if ¬finite then some .notFinite
        else if spec.kind = .int ∧ ¬whole then some .notWhole
        else if h < spec.minimum then some .belowMinimum
        else if spec.fraction ∧ h > 100 then some .aboveOne
        else if h > largest then some .tooLarge
        else none
      | _ => some .notNumber

/-- "a number below its minimum, a fraction above 1, a number too large to be exact, a value of
the wrong type, a key that is no setting, or a string that is not printable ASCII on one line is
refused when the user's own file is loaded." (DR-021.c13) -/
@[dr_claim "DR-021.c13"]
theorem bad_values_refused (specs : List (String × Spec)) (key : String) :
    -- a key that is no setting
    (specs.lookup key = none → ∀ v, checkSetting specs key v ≠ none) ∧
    ∀ spec, specs.lookup key = some spec →
      -- a value of the wrong type
      (spec.kind ≠ .str → ∀ v, (∀ h i w f, v ≠ .num h i w f) → checkSetting specs key v ≠ none) ∧
      (spec.kind = .str → ∀ v, (∀ b c, v ≠ .str b c) → checkSetting specs key v ≠ none) ∧
      -- a string that is not printable ASCII on one line
      (spec.kind = .str → ∀ b, checkSetting specs key (.str b true) ≠ none) ∧
      -- a number below its minimum
      (spec.kind ≠ .str → ∀ h i w, h < spec.minimum → checkSetting specs key (.num h i w true) ≠ none) ∧
      -- a fraction above 1
      (spec.kind ≠ .str → spec.fraction = true → ∀ h i w, h > 100 →
        checkSetting specs key (.num h i w true) ≠ none) ∧
      -- a number too large to be exact
      (spec.kind ≠ .str → ∀ h i w f, h > largest → checkSetting specs key (.num h i w f) ≠ none) := by
  refine ⟨fun h v => by simp [checkSetting, h], fun spec hs => ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hk v hv
    cases v with
    | num h i w f => exact absurd rfl (hv h i w f)
    | _ => simp [checkSetting, hs, hk]
  · intro hk v hv
    cases v with
    | str b c => exact absurd rfl (hv b c)
    | _ => simp [checkSetting, hs, hk]
  · intro hk b
    cases b <;> simp [checkSetting, hs, hk]
  · intro hk h i w hlt
    simp only [checkSetting, hs, hk, if_false]
    repeat (first | split | simp_all | omega)
  · intro hk hf h i w hgt
    simp only [checkSetting, hs, hk, if_false]
    repeat (first | split | simp_all | omega)
  · intro hk h i w f hgt
    simp only [checkSetting, hs, hk, if_false]
    repeat (first | split | simp_all | omega)

/-- `values[key] = value`, on an association list: the first entry for the key is replaced, or
one is added at the end. -/
def setKey {V : Type} : List (String × V) → String → V → List (String × V)
  | [], k, v => [(k, v)]
  | (k', v') :: r, k, v => if k' = k then (k, v) :: r else (k', v') :: setKey r k v

theorem lookup_setKey_ne {V : Type} (l : List (String × V)) (k k' : String) (v : V)
    (hne : k' ≠ k) : (setKey l k' v).lookup k = l.lookup k := by
  have h : (k == k') = false := beq_false_of_ne (fun e => hne e.symm)
  induction l with
  | nil => simp [setKey, List.lookup, h]
  | cons kv r ih =>
    obtain ⟨a, b⟩ := kv
    by_cases ha : a = k'
    · subst ha
      simp [setKey, List.lookup, h]
    · simp only [setKey, ha, if_false, List.lookup]
      split <;> simp_all

theorem lookup_setKey_eq {V : Type} (l : List (String × V)) (k : String) (v : V) :
    (setKey l k v).lookup k = some v := by
  induction l with
  | nil => simp [setKey, List.lookup]
  | cons kv r ih =>
    obtain ⟨a, b⟩ := kv
    by_cases ha : a = k
    · subst ha; simp [setKey, List.lookup]
    · have : (k == a) = false := beq_false_of_ne (fun e => ha e.symm)
      simp only [setKey, ha, if_false, List.lookup, this]
      exact ih

/-- What `read_settings` builds: every value, the ones the workspace decided, and the settings
it warned about. -/
structure Read (V : Type) where
  values : List (String × V)
  decided : List (String × V)
  warnings : List String

/-- One entry of the workspace's file, `none` when it is no setting or its value is refused:
that, or a setting the workspace may not set to that value (`ok`: one it may hold, up to ten
times its default), is warned about; the same value as yours is nothing to decide; anything else
is set. -/
def step {V : Type} [DecidableEq V] (ok : String → V → Bool) (acc : Read V)
    (kv : String × Option V) : Read V :=
  match kv.2 with
  | none => { acc with warnings := acc.warnings ++ [kv.1] }
  | some v =>
    if acc.values.lookup kv.1 = some v then acc
    else if ok kv.1 v then
      { acc with values := setKey acc.values kv.1 v, decided := setKey acc.decided kv.1 v }
    else { acc with warnings := acc.warnings ++ [kv.1] }

@[py_mirror "logic.settings.read_settings"]
def readSettings {V : Type} [DecidableEq V] (ok : String → V → Bool)
    (own : List (String × V)) (workspace : List (String × Option V)) : Read V :=
  workspace.foldl (step ok) ⟨own, [], []⟩

theorem step_keeps {V : Type} [DecidableEq V] (ok : String → V → Bool) (k : String)
    (hk : ∀ v, ok k v = false) (acc : Read V) (kv : String × Option V) :
    (step ok acc kv).values.lookup k = acc.values.lookup k := by
  unfold step
  split
  · rfl
  · split
    · rfl
    · split
      · rename_i v _ _ hok
        exact lookup_setKey_ne _ _ _ _ (fun he => by subst he; simp_all)
      · rfl

theorem fold_keeps {V : Type} [DecidableEq V] (ok : String → V → Bool) (k : String)
    (hk : ∀ v, ok k v = false) (ws : List (String × Option V)) (acc : Read V) :
    (ws.foldl (step ok) acc).values.lookup k = acc.values.lookup k := by
  induction ws generalizing acc with
  | nil => rfl
  | cons kv r ih => simp only [List.foldl]; rw [ih, step_keeps ok k hk]

theorem fold_warnings_grow {V : Type} [DecidableEq V] (ok : String → V → Bool)
    (ws : List (String × Option V)) (acc : Read V) (x : String) (hx : x ∈ acc.warnings) :
    x ∈ (ws.foldl (step ok) acc).warnings := by
  induction ws generalizing acc with
  | nil => exact hx
  | cons kv r ih =>
    apply ih
    unfold step
    split
    · simp [hx]
    · split
      · exact hx
      · split
        · exact hx
        · simp [hx]

/-- "Settings for time, processes, disk, memory, the network or the shell check are read only
from the user's own config file; in a workspace's file they are ignored, with a warning"
(DR-021.c14): for a setting the workspace may not set, the value in force is yours, whatever its
file says; and a value there that differs from yours is warned about. -/
@[dr_claim "DR-021.c14"]
theorem workspace_cannot_set_the_rest {V : Type} [DecidableEq V] (ok : String → V → Bool)
    (own : List (String × V)) (workspace : List (String × Option V)) (k : String)
    (hk : ∀ v, ok k v = false) :
    (readSettings ok own workspace).values.lookup k = own.lookup k ∧
    ∀ v, (k, some v) ∈ workspace → own.lookup k ≠ some v →
      k ∈ (readSettings ok own workspace).warnings := by
  refine ⟨fold_keeps ok k hk workspace _, fun v hmem hne => ?_⟩
  unfold readSettings
  suffices ∀ (acc : Read V), acc.values.lookup k = own.lookup k →
      k ∈ (workspace.foldl (step ok) acc).warnings from this _ rfl
  induction workspace with
  | nil => simp at hmem
  | cons kv r ih =>
    intro acc hacc
    simp only [List.foldl]
    rcases List.mem_cons.mp hmem with he | hr
    · subst he
      apply fold_warnings_grow
      simp [step, hacc, hne, hk]
    · exact ih hr _ (by rw [step_keeps ok k hk, hacc])

/-- "Nothing in a workspace's file stops AutoSE from starting: an unknown key or a bad value
there is ignored with a warning too." (DR-021.c16): reading the workspace's entries always gives
a result, and every entry that is no setting or holds a refused value is among its warnings. -/
@[dr_claim "DR-021.c16"]
theorem bad_workspace_entries_warned {V : Type} [DecidableEq V] (ok : String → V → Bool)
    (own : List (String × V)) (workspace : List (String × Option V)) (k : String)
    (hk : (k, none) ∈ workspace) : k ∈ (readSettings ok own workspace).warnings := by
  unfold readSettings
  suffices ∀ (acc : Read V), k ∈ (workspace.foldl (step ok) acc).warnings from this _
  induction workspace with
  | nil => simp at hk
  | cons kv r ih =>
    intro acc
    simp only [List.foldl]
    rcases List.mem_cons.mp hk with he | hr
    · subst he
      exact fold_warnings_grow ok r _ k (by simp [step])
    · exact ih hr _

theorem fold_decided_ok {V : Type} [DecidableEq V] (ok : String → V → Bool)
    (ws : List (String × Option V)) (acc : Read V)
    (h : ∀ k v, acc.decided.lookup k = some v → ok k v = true) :
    ∀ k v, (ws.foldl (step ok) acc).decided.lookup k = some v → ok k v = true := by
  induction ws generalizing acc with
  | nil => exact h
  | cons kv r ih =>
    apply ih
    intro k v hl
    unfold step at hl
    split at hl
    · exact h k v hl
    · split at hl
      · exact h k v hl
      · split at hl
        · rename_i w _ _ hok
          by_cases hkk : kv.1 = k
          · subst hkk
            rw [lookup_setKey_eq] at hl
            cases hl; exact hok
          · rw [lookup_setKey_ne _ _ _ _ hkk] at hl
            exact h k v hl
        · exact h k v hl

/-- "a workspace's own `.autose/config.yaml` may set only the settings that shape what is shown
or sent to the model (how many lines `read_file` returns, how much of a stage's output is kept),
and each to at most ten times its default." (DR-021.c17): every value the workspace's file
decided is one `ok` allows: a setting it may hold, within its bound. -/
@[dr_claim "DR-021.c17"]
theorem workspace_values_within_bounds {V : Type} [DecidableEq V] (ok : String → V → Bool)
    (own : List (String × V)) (workspace : List (String × Option V)) (k : String) (v : V)
    (h : (readSettings ok own workspace).decided.lookup k = some v) : ok k v = true :=
  fold_decided_ok ok workspace _ (by simp [List.lookup]) k v h

end AutoSE.Providers.Settings
