/-
DR-026 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Session.Store
import AutoSEModel.Py.StrLemmas
import AutoSEModel.Py.Effects
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Common.Changes
import PyExtracted.Src.Logic.Persistence

namespace AutoSE.DR.DR_026

/-- The extracted `_safe_id` is the model's `safeId`. -/
@[py_refines "logic.persistence._safe_id"]
theorem safe_id_refines (s : String) :
    Py.«logic».«persistence».«_safe_id» s = pure (AutoSE.Session.Store.safeId s) := by
  have hf : (s.toList.map String.singleton).filter
        (fun ch => Py.Str.isalnum ch || Py.Str.contains "-_" ch) =
      (s.toList.filter AutoSE.Session.Store.safeChar).map String.singleton := by
    rw [List.filter_map]
    have e : ((fun ch => Py.Str.isalnum ch || Py.Str.contains "-_" ch) ∘ String.singleton) =
        AutoSE.Session.Store.safeChar := by
      funext c
      simp only [Function.comp, Py.Str.isalnum_singleton, Py.Str.contains_dash_underscore,
        AutoSE.Session.Store.safeChar, Bool.or_assoc]
    rw [e]
  have hj : Py.Str.join "" ((s.toList.filter AutoSE.Session.Store.safeChar).map String.singleton) =
      String.ofList (s.toList.filter AutoSE.Session.Store.safeChar) :=
    Py.Str.join_empty_singletons _
  unfold Py.«logic».«persistence».«_safe_id» AutoSE.Session.Store.safeId
  simp only [List.map_id', hf, hj, Py.bool_string, pure_bind, Py.Str.truthy_ofList]
  cases h : (s.toList.filter AutoSE.Session.Store.safeChar).isEmpty <;> rfl

/-- DR-026.c5 on the extracted `_safe_id`: what it gives is one non-empty path component with no
`/`, `.` or `\`, so nothing derived from an id can name a file outside the sessions directory. -/
@[dr_claim "DR-026.c5"]
theorem extracted_safe_id_cannot_escape (s : String) :
    ∃ out, Py.«logic».«persistence».«_safe_id» s = pure out ∧
      '/' ∉ out.toList ∧ '.' ∉ out.toList ∧ '\\' ∉ out.toList ∧ out.toList ≠ [] :=
  ⟨_, safe_id_refines s, AutoSE.Session.Store.safe_id_cannot_escape s⟩

open Py Py.Effects in
section
/-- `_existed`, as a value. -/
def existed (c : Option Py.Bytes) (p : String) : Bool := c.isSome || !(["", "absent"].contains p)

theorem existed_eq (c : Option Py.Bytes) (p : String) :
    Py.«logic».«common».«changes».«_existed» c p = pure (existed c p) := rfl

/-- A fingerprint of held content, `size:digest`, is neither unknown nor `ABSENT`. -/
theorem colon_ne (a b : String) : a ++ ":" ++ b ≠ "" ∧ a ++ ":" ++ b ≠ "absent" := by
  constructor <;> intro h
  · have := congrArg String.length h; simp at this
  · have := congrArg String.toList h
    have hm : ':' ∈ (a ++ ":" ++ b).toList := by simp
    rw [this] at hm; revert hm; decide

theorem fingerprint_held {G : List (String × Value) → Prop} {P : Call → Prop} (b : Py.Bytes)
    (hP : ∀ n a, P ⟨n, a⟩) :
    Triple G (Py.«logic».«common».«changes».«fingerprint» (some b))
      (fun s => s ≠ "" ∧ s ≠ "absent") P := by
  unfold Py.«logic».«common».«changes».«fingerprint»
  simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
  refine triple_seq ?_ fun a => triple_seq ?_ fun b => triple_pure _ (colon_ne _ _)
  · exact triple_seq (triple_pure _ trivial) fun _ => triple_pure _ trivial
  · exact triple_seq (triple_seq (triple_ext _ _ (hP _ _)) fun v => triple_ext _ _ (hP _ _))
      fun v => quiet_string v G P

theorem side_print_existed {G : List (String × Value) → Prop} {P : Call → Prop}
    (c : Option Py.Bytes) (p : String) (held : Bool) (hP : ∀ n a, P ⟨n, a⟩) :
    Triple G (Py.«logic».«common».«changes».«_side_print» c p held)
      (fun s => existed .none s = existed c p) P := by
  unfold Py.«logic».«common».«changes».«_side_print»
  cases c with
  | some b =>
    simp only [Option.isSome_some, ite_true]
    refine triple_weaken (fingerprint_held b hP) (fun s ⟨h1, h2⟩ => ?_) (fun _ h => h)
    simp [existed, h1, h2]
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, Py.bool_string]
    by_cases hp : p = ""
    · subst hp
      cases held <;> simp [Py.truthy] <;> exact triple_pure _ (by simp [existed, Py.«logic».«common».«changes».«ABSENT»])
    · simp [Py.truthy, hp]
      exact triple_pure _ (by simp [existed])


/-- `FileChange.kind`, as a value: from whether each side existed. -/
def kindOf (c : Py.«logic».«common».«changes».«FileChange») : String :=
  if !existed c.before c.before_print then "created"
  else if !existed c.after c.after_print then "deleted" else "modified"

theorem kind_eq (c : Py.«logic».«common».«changes».«FileChange») :
    Py.«logic».«common».«changes».«FileChange».«kind» c = pure (kindOf c) := by
  unfold Py.«logic».«common».«changes».«FileChange».«kind» kindOf
  simp only [existed_eq, pure_bind]
  split <;> (try split) <;> rfl

theorem without_content_keeps_kind {G : List (String × Value) → Prop} {P : Call → Prop}
    (c : Py.«logic».«common».«changes».«FileChange») (r : String) (hP : ∀ n a, P ⟨n, a⟩) :
    Triple G (Py.«logic».«common».«changes».«FileChange».«without_content» c r)
      (fun d => kindOf d = kindOf c ∧ d.path = c.path ∧ d.before = .none ∧ d.after = .none ∧
        d.restorable = false ∧ (r ≠ "" → d.reason ≠ "")) P := by
  unfold Py.«logic».«common».«changes».«FileChange».«without_content»
    Py.«logic».«common».«changes».«FileChange».«original»
    Py.«logic».«common».«changes».«FileChange».«result»
  simp only [Py.bool_string]
  refine triple_bind (Q := fun v1 => r ≠ "" → v1 ≠ "") ?_ fun v1 h1 => ?_
  · by_cases hr : c.reason = ""
    · simp [hr, Py.truthy]; exact triple_pure _ id
    · simp [hr, Py.truthy]; exact triple_pure _ (fun _ => hr)
  refine triple_bind (side_print_existed _ _ _ hP) fun v2 h2 => ?_
  refine triple_bind (side_print_existed _ _ _ hP) fun v3 h3 => ?_
  refine triple_pure _ ⟨?_, rfl, rfl, rfl, rfl, h1⟩
  simp only [kindOf, h2, h3]

/-- DR-026.c17 on the extracted `FileChange.without_content`: whatever the oracle answers (the
fingerprints it takes of the content it drops), the change it returns keeps the path and the kind
(#101), holds no content, is unrestorable, and has a reason when it is given one. -/
@[dr_claim "DR-026.c17"]
theorem extracted_dropped_content_keeps_kind (c : Py.«logic».«common».«changes».«FileChange»)
    (r : String) :
    Calls (Py.«logic».«common».«changes».«FileChange».«without_content» c r) (fun _ => True) ∧
    Triple (fun _ => True) (Py.«logic».«common».«changes».«FileChange».«without_content» c r)
      (fun d => Py.«logic».«common».«changes».«FileChange».«kind» d =
          Py.«logic».«common».«changes».«FileChange».«kind» c ∧ d.path = c.path ∧
        d.before = .none ∧ d.after = .none ∧ d.restorable = false ∧ (r ≠ "" → d.reason ≠ ""))
      (fun _ => True) :=
  ⟨triple_weaken (without_content_keeps_kind c r (fun _ _ => trivial)) (fun _ _ => trivial)
      (fun _ h => h),
   triple_weaken (without_content_keeps_kind c r (fun _ _ => trivial))
      (fun d ⟨hk, h⟩ => ⟨by rw [kind_eq, kind_eq, hk], h⟩) (fun _ h => h)⟩

end

section
open Py Py.Effects

/-- The file name `_path` joins onto the sessions directory: one component, `<safe>.json`. -/
def SafeName (c : Py.Call) : Prop :=
  c.name = "pathlib.Path.__truediv__" → ∃ root out, c.args = [root, .str (out ++ ".json")] ∧
    '/' ∉ out.toList ∧ '.' ∉ out.toList ∧ '\\' ∉ out.toList ∧ out.toList ≠ []

/-- DR-026.c5 on the extracted `FileSessionStore._path`: the only path it builds is the sessions
directory joined with `<id reduced>.json`, one component with no separator or dot of its own. -/
@[dr_claim "DR-026.c5"]
theorem extracted_path_in_sessions_dir (self : Value) (sid : String) :
    Calls (Py.«logic».«persistence».«FileSessionStore».«_path» self sid) SafeName := by
  unfold Py.«logic».«persistence».«FileSessionStore».«_path»
  obtain ⟨out, hout, h1, h2, h3, h4⟩ := extracted_safe_id_cannot_escape sid
  simp only [hout, pure_bind]
  exact triple_seq (triple_of_silent (silent_getAttr _ _)) fun root =>
    triple_ext _ _ fun _ => ⟨root, out, rfl, h1, h2, h3, h4⟩

end

section
open Py Py.Effects

/-- DR-026.c7 on the extracted `_is_format`: a stored record is read only when its `version` is
exactly the format this build writes (an `int`, not a `bool`); any other version is refused. -/
@[dr_claim "DR-026.c7"]
theorem is_format_only_version (v : Value) (w w' : World)
    (h : Py.run (Py.«logic».«persistence».«_is_format» v) w = some (.ok true, w')) :
    v = .int Py.«logic».«persistence».«SESSION_FORMAT_VERSION» := by
  unfold Py.«logic».«persistence».«_is_format» at h
  by_cases h1 : v.isa "int" = true
  · by_cases h2 : v.isa "bool" = true
    · simp [h1, h2, run_bind, run_pure] at h
    · cases v
      case int i =>
        simp [Value.isa, Value.typeName, fromValue, Py.eq_int, run_bind, run_pure] at h
        simp [h]
      case bool b => simp [Value.isa, Value.typeName] at h2
      all_goals
        simp only [h1, h2, ite_true, Bool.not_false, Bool.false_eq_true, ite_false, run_bind] at h
        simp only [fromValue, map_eq_pure_bind, Value.castError, Value.typeError, Py.builtinRaise,
          Py.raise, run_bind, run_modify, run_throw] at h
        cases h
  · simp [h1, run_bind, run_pure] at h

end

end AutoSE.DR.DR_026
