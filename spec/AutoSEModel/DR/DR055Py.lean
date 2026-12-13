/-
DR-055 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`); the
extracted `_compact` (a `partial_fixpoint`), by fixpoint induction (`Py.Effects.triple_admissible`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Py.StrLemmas
import AutoSEModel.Py.ValueLemmas
import PyExtracted.Src.Logic.Common.Trace

namespace AutoSE.DR.DR_055

open Py Py.Effects

/-- "Per tool call: the tool, its arguments, the stage, `done` / `failed` / `refused`, the elapsed
milliseconds, and the result preview the event carried." (DR-055.c9): a stored step keeps those
keys, and its status is one of the three. -/
@[dr_claim "DR-055.c9"]
theorem step_keeps_what_the_event_carried :
    (["tool", "args", "stage", "status", "elapsed_ms", "preview"].all
      (· ∈ Py.«logic».«common».«trace».«_TOOL_KEYS»)) = true ∧
    Py.«logic».«common».«trace».«_STEP_STATUSES» = ["done", "failed", "refused"] := by
  decide +kernel

/-- `_text(value, limit)` is at most `limit + 1` characters (the cut and its `…`). -/
theorem text_bound {G : List (String × Value) → Prop} (v : Value) (n : Nat) :
    Triple G (Py.«logic».«common».«trace».«_text» v n) (fun s => s.length ≤ n + 1)
      (fun _ => True) := by
  unfold Py.«logic».«common».«trace».«_text»
  refine triple_bind (Q := fun _ => True) ?_ fun t _ => ?_
  · split
    · exact triple_pure _ trivial
    · exact triple_strM v
  simp only [Py.len_string, pure_bind]
  split
  · rename_i h; exact triple_pure _ (by simp at h; omega)
  · refine triple_pure _ ?_
    have h1 := Py.Str.rstrip_length (Py.Str.slice t none (some (n : Int)))
    have h2 := Py.Str.slice_prefix_length t n
    have h3 : "…".length = 1 := by decide
    simp [h3]; omega

/-- A leaf of a compacted value: a scalar, or a string of at most 201 characters (an argument cut
at 200 and its `…`), or the text of a float that is not finite. -/
def Leaf (v : Value) : Prop :=
  v = .none ∨ (∃ i, v = .int i) ∨ (∃ f, v = .float f) ∨
  (∃ t, v = .str t ∧ (t.length ≤ 201 ∨ ∃ f, t = Value.pyRepr (.float f)))

/-- Within the bounds, `k` levels of containers left: leaves; lists of at most 20 items; dicts of
at most 20 entries whose keys are strings of at most 81 characters. -/
def Bnd : Nat → Value → Prop
  | 0, v => Leaf v
  | k + 1, v => Leaf v ∨ (∃ xs, v = .list xs ∧ xs.length ≤ 20 ∧ ∀ x ∈ xs, Bnd k x) ∨
      (∃ es, v = .dict es ∧ es.length ≤ 20 ∧
        ∀ e ∈ es, (∃ t, e.1 = .str t ∧ t.length ≤ 81) ∧ Bnd k e.2)

theorem leaf_bnd (k : Nat) (v : Value) (h : Leaf v) : Bnd k v := by
  cases k <;> simp only [Bnd] <;> first | exact h | exact Or.inl h

theorem singletons_length {α} : ∀ (bs : List (List α)), (∀ b ∈ bs, ∃ p, b = [p]) →
    bs.flatten.length = bs.length
  | [], _ => rfl
  | b :: rest, h => by
    obtain ⟨p, rfl⟩ := h b List.mem_cons_self
    simp [singletons_length rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem compact_bounded_ind :
    ∀ v (d : Int), Triple (fun _ => True) (Py.«logic».«common».«trace».«_compact» v d)
      (Bnd (3 - d).toNat) (fun _ => True) := by
  refine Py.«logic».«common».«trace».«_compact».fixpoint_induct
    (fun f => ∀ v (d : Int), Triple (fun _ => True) (f v d) (Bnd (3 - d).toNat) (fun _ => True)) ?_ ?_
  · apply Lean.Order.admissible_pi; intro v
    apply Lean.Order.admissible_pi; intro d
    exact Lean.Order.admissible_apply
      (fun _ (g : Int → M Value) => Triple (fun _ => True) (g d) (Bnd (3 - d).toNat) (fun _ => True)) v
      (Lean.Order.admissible_apply (fun d (m : M Value) => Triple (fun _ => True) m (Bnd (3 - d).toNat) (fun _ => True)) d
        (triple_admissible _ _ _))
  · intro f ih v d
    have textLeaf : ∀ (m : M String), Triple (fun _ => True) m (fun t => t.length ≤ 201)
        (fun _ => True) → Triple (fun _ => True) (do let t ← m; pure (toValue t))
          (Bnd (3 - d).toNat) (fun _ => True) := fun m hm =>
      triple_bind hm fun t ht =>
        triple_pure _ (leaf_bnd _ _ (Or.inr (Or.inr (Or.inr ⟨t, rfl, Or.inl ht⟩))))
    have cut : ∀ c : Value, Triple (fun _ => True)
        (Py.«logic».«common».«trace».«_text» c Py.«logic».«common».«trace».«TRACE_ARGUMENT_CHARS»)
        (fun t => t.length ≤ 201) (fun _ => True) := fun c => text_bound c 200
    simp only []
    split
    · refine triple_bind (quiet_option quiet_int v _ _) fun o _ => triple_pure _ (leaf_bnd _ _ ?_)
      cases o with
      | none => exact Or.inl rfl
      | some i => exact Or.inr (Or.inl ⟨i, rfl⟩)
    split
    · refine triple_bind (Q := fun _ => True) ?_ fun b _ => ?_
      · exact triple_seq (triple_seq (triple_map _ (quiet_float v _ _)) fun x =>
          triple_ext _ _ trivial) fun r => quiet_bool r _ _
      split
      · exact triple_bind (quiet_float v _ _) fun x _ =>
          triple_pure _ (leaf_bnd _ _ (Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))))
      · exact triple_bind (Q := fun t => ∃ f : Float, t = Value.pyRepr (.float f))
          (triple_bind (quiet_float v _ _) fun x _ =>
            triple_weaken (triple_of_eq_pure (a := Value.pyRepr (.float x)) rfl)
              (fun t ht => ⟨x, ht⟩) (fun _ h => h))
          fun t ⟨f, hf⟩ => triple_pure _ (leaf_bnd _ _ (Or.inr (Or.inr (Or.inr ⟨t, rfl, Or.inr ⟨f, hf⟩⟩))))
    split
    · exact textLeaf _ (triple_bind (quiet_string v _ _) fun c _ => cut _)
    split
    · exact textLeaf _ (triple_bind (triple_strM v) fun c _ => cut _)
    rename_i hdepth
    have hd3 : d < 3 := by
      simp [Py.«logic».«common».«trace».«_MAX_DEPTH»] at hdepth; omega
    have hk : (3 - d).toNat = (3 - (d + 1)).toNat + 1 := by omega
    split
    · rw [hk]
      refine triple_bind (Q := fun es : Py.Dict Value Value => es.entries.length ≤ 20 ∧
          ∀ e ∈ es.entries, (∃ t, e.1 = .str t ∧ t.length ≤ 81) ∧ Bnd (3 - (d + 1)).toNat e.2) ?_
        fun es hes => triple_pure _ (Or.inr (Or.inr ⟨_, rfl, by simpa using hes.1, fun e he => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
          exact hes.2 e' he'⟩))
      refine triple_bind (Q := fun l : List (Value × Value) => l.length ≤ 20) ?_ fun l hl => ?_
      · exact triple_bind (Q := fun _ => True)
          (triple_bind (quiet_dict quiet_value quiet_value v _ _) fun _ _ => triple_pure _ trivial)
          fun _ _ => triple_pure _ (Py.List.slice_length _ 20)
      let PE : Value × Value → Prop := fun p =>
        (∃ t, p.1 = .str t ∧ t.length ≤ 81) ∧ Bnd (3 - (d + 1)).toNat p.2
      refine triple_bind (Q := fun r : List (Value × Value) => r.length ≤ 20 ∧ ∀ p ∈ r, PE p) ?_
        fun r hr => triple_pure _ ⟨Nat.le_trans (Py.Dict.ofList_length r) hr.1,
          fun e he => hr.2 e (Py.Dict.ofList_mem r e he)⟩
      rw [map_eq_pure_bind]
      refine triple_bind (triple_mapM_all _ (fun b => ∃ p, b = [p] ∧ PE p) l fun kv _ => ?_)
        fun bs ⟨hlen, hbs⟩ => triple_pure _ ⟨?_, ?_⟩
      · rw [map_eq_pure_bind]
        refine triple_bind (Q := PE) ?_ fun p hp => triple_pure _ ⟨p, rfl, hp⟩
        exact triple_bind (Q := fun k : Value => ∃ t, k = .str t ∧ t.length ≤ 81)
          (triple_bind (text_bound kv.1 80) fun t ht => triple_pure _ ⟨t, rfl, ht⟩)
          fun k hk => triple_bind (ih kv.2 (d + 1)) fun x hx => triple_pure _ ⟨hk, hx⟩
      · rw [singletons_length bs (fun b hb => by obtain ⟨p, hp, _⟩ := hbs b hb; exact ⟨p, hp⟩), hlen]
        exact hl
      · intro p hp
        obtain ⟨b, hb, hpb⟩ := List.mem_flatten.mp hp
        obtain ⟨q, rfl, hq⟩ := hbs b hb
        simp at hpb; subst hpb; exact hq
    split
    · rw [hk]
      refine triple_bind (Q := fun l : List Value => l.length ≤ 20)
        (triple_bind (Q := fun _ => True) (triple_iter v) fun _ _ =>
          triple_pure _ (Py.List.slice_length _ 20)) fun l hl => ?_
      refine triple_bind (Q := fun r : List Value => r.length ≤ 20 ∧ ∀ x ∈ r, Bnd (3 - (d + 1)).toNat x) ?_
        fun r hr => triple_pure _ (Or.inr (Or.inl ⟨_, rfl, by simpa using hr.1, fun x hx => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          exact hr.2 y hy⟩))
      rw [map_eq_pure_bind]
      refine triple_bind (triple_mapM_all _ (fun b => ∃ p, b = [p] ∧ Bnd (3 - (d + 1)).toNat p) l
        fun x _ => ?_) fun bs ⟨hlen, hbs⟩ => triple_pure _ ⟨?_, ?_⟩
      · rw [map_eq_pure_bind]
        exact triple_bind (ih x (d + 1)) fun y hy => triple_pure _ ⟨y, rfl, hy⟩
      · rw [singletons_length bs (fun b hb => by obtain ⟨p, hp, _⟩ := hbs b hb; exact ⟨p, hp⟩), hlen]
        exact hl
      · intro p hp
        obtain ⟨b, hb, hpb⟩ := List.mem_flatten.mp hp
        obtain ⟨q, rfl, hq⟩ := hbs b hb
        simp at hpb; subst hpb; exact hq
    · exact textLeaf _ (triple_bind (triple_strM v) fun c _ => cut _)

/-- DR-055.c4 on the extracted `_compact`, whatever the oracle answers (`math.isfinite`, an outside
object's `__str__`): an argument value comes out with every string at most 201 characters (cut at
200, then `…`; a float that is not finite is its own short text), every list and dict at most 20
items, dict keys at most 81 characters, and no container below three levels. -/
@[dr_claim "DR-055.c4"]
theorem extracted_compact_bounded (v : Value) :
    Triple (fun _ => True) (Py.«logic».«common».«trace».«_compact» v 0) (Bnd 3) (fun _ => True) :=
  compact_bounded_ind v 0

end AutoSE.DR.DR_055
