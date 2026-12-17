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

/-- A value as written in the file: a number (in hundredths, whether it is whole, whether it is
finite), a string (whether it is blank after trimming, whether it holds a control character), a
boolean, or anything else. -/
inductive Val
  | num (hundredths : Int) (whole : Bool) (finite : Bool)
  | str (blank : Bool) (control : Bool)
  | bool
  | other
  deriving DecidableEq, Repr

/-- Why a value is refused, in the order `check_setting` tests. -/
inductive Refusal | unknown | notText | notOneLine | notNumber | notWhole | notFinite
  | belowMinimum | aboveOne
  deriving DecidableEq, Repr

@[py_mirror "logic.settings.check_setting"]
def checkSetting (specs : List (String × Spec)) (key : String) (v : Val) : Option Refusal :=
  match specs.lookup key with
  | none => some .unknown
  | some spec =>
    if spec.kind = .str then
      match v with
      | .str blank control =>
        if blank then some .notText else if control then some .notOneLine else none
      | _ => some .notText
    else
      match v with
      | .num h whole finite =>
        if spec.kind = .int ∧ ¬whole then some .notWhole
        else if ¬finite then some .notFinite
        else if h < spec.minimum then some .belowMinimum
        else if spec.fraction ∧ h > 100 then some .aboveOne
        else none
      | _ => some .notNumber

/-- "a number below its minimum, a fraction above 1, a value of the wrong type, a key that is no
setting, or a string with a control character is refused when the file is loaded." (DR-021.c13) -/
@[dr_claim "DR-021.c13"]
theorem bad_values_refused (specs : List (String × Spec)) (key : String) :
    -- a key that is no setting
    (specs.lookup key = none → ∀ v, checkSetting specs key v ≠ none) ∧
    ∀ spec, specs.lookup key = some spec →
      -- a value of the wrong type
      (spec.kind ≠ .str → ∀ v, (∀ h w f, v ≠ .num h w f) → checkSetting specs key v ≠ none) ∧
      (spec.kind = .str → ∀ v, (∀ b c, v ≠ .str b c) → checkSetting specs key v ≠ none) ∧
      -- a string with a control character
      (spec.kind = .str → ∀ b, checkSetting specs key (.str b true) ≠ none) ∧
      -- a number below its minimum
      (spec.kind ≠ .str → ∀ h w, h < spec.minimum → checkSetting specs key (.num h w true) ≠ none) ∧
      -- a fraction above 1
      (spec.kind ≠ .str → spec.fraction = true → ∀ h w, h > 100 →
        checkSetting specs key (.num h w true) ≠ none) := by
  refine ⟨fun h v => by simp [checkSetting, h], fun spec hs => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hk v hv
    cases v with
    | num h w f => exact absurd rfl (hv h w f)
    | _ => simp [checkSetting, hs, hk]
  · intro hk v hv
    cases v with
    | str b c => exact absurd rfl (hv b c)
    | _ => simp [checkSetting, hs, hk]
  · intro hk b
    cases b <;> simp [checkSetting, hs, hk]
  · intro hk h w hlt
    simp only [checkSetting, hs, hk, if_false]
    split <;> (try simp) <;> split <;> simp_all
  · intro hk hf h w hgt
    simp only [checkSetting, hs, hk, if_false]
    split <;> (try simp) <;> split <;> (try simp_all) <;> split <;> simp_all <;> omega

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

/-- What `read_settings` builds: every value, the ones the workspace decided, and the settings
it warned about. -/
structure Read (V : Type) where
  values : List (String × V)
  decided : List (String × V)
  warnings : List String

/-- One entry of the workspace's file: the same value as yours is nothing to decide; a setting
the workspace may set is set; any other is ignored with a warning. -/
def step {V : Type} [DecidableEq V] (workspaceOk : String → Bool) (acc : Read V)
    (kv : String × V) : Read V :=
  if acc.values.lookup kv.1 = some kv.2 then acc
  else if workspaceOk kv.1 then
    { acc with values := setKey acc.values kv.1 kv.2, decided := setKey acc.decided kv.1 kv.2 }
  else { acc with warnings := acc.warnings ++ [kv.1] }

@[py_mirror "logic.settings.read_settings"]
def readSettings {V : Type} [DecidableEq V] (workspaceOk : String → Bool)
    (own workspace : List (String × V)) : Read V :=
  workspace.foldl (step workspaceOk) ⟨own, [], []⟩

theorem step_keeps {V : Type} [DecidableEq V] (ok : String → Bool) (k : String)
    (hk : ok k = false) (acc : Read V) (kv : String × V) :
    (step ok acc kv).values.lookup k = acc.values.lookup k := by
  unfold step
  split
  · rfl
  · split
    · rename_i hok
      exact lookup_setKey_ne _ _ _ _ (fun he => by subst he; simp_all)
    · rfl

theorem fold_keeps {V : Type} [DecidableEq V] (ok : String → Bool) (k : String)
    (hk : ok k = false) (ws : List (String × V)) (acc : Read V) :
    (ws.foldl (step ok) acc).values.lookup k = acc.values.lookup k := by
  induction ws generalizing acc with
  | nil => rfl
  | cons kv r ih => simp only [List.foldl]; rw [ih, step_keeps ok k hk]

theorem fold_warnings_grow {V : Type} [DecidableEq V] (ok : String → Bool)
    (ws : List (String × V)) (acc : Read V) (x : String) (hx : x ∈ acc.warnings) :
    x ∈ (ws.foldl (step ok) acc).warnings := by
  induction ws generalizing acc with
  | nil => exact hx
  | cons kv r ih =>
    apply ih
    unfold step
    split
    · exact hx
    · split
      · exact hx
      · simp [hx]

/-- "Settings for time, processes, disk, memory, the network or the shell check are read only
from the user's own config file; in a workspace's file they are ignored, with a warning"
(DR-021.c14): for a setting the workspace may not set, the value in force is yours, whatever its
file says; and a value there that differs from yours is warned about. -/
@[dr_claim "DR-021.c14"]
theorem workspace_cannot_set_the_rest {V : Type} [DecidableEq V] (ok : String → Bool)
    (own workspace : List (String × V)) (k : String) (hk : ok k = false) :
    (readSettings ok own workspace).values.lookup k = own.lookup k ∧
    ∀ v, (k, v) ∈ workspace → own.lookup k ≠ some v → k ∈ (readSettings ok own workspace).warnings := by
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

end AutoSE.Providers.Settings
