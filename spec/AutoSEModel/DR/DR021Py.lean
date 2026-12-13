/-
DR-021 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`): the extracted
`_deep_merge` (a `partial_fixpoint`), with the program logic of `AutoSEModel/Py/Effects.lean`.
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Py.ValueLemmas
import PyExtracted.Src.Logic.Config

namespace AutoSE.DR.DR_021

open Py Py.Effects

/-- `_deep_merge` makes no outside call, by fixpoint induction (`triple_admissible`): its recursive
call, on nested tables, makes none either. -/
theorem deep_merge_calls_nothing (b o : Py.Dict String Py.Value) :
    Calls (Py.«logic».«config».«_deep_merge» b o) (fun _ => False) := by
  refine Py.«logic».«config».«_deep_merge».fixpoint_induct
    (fun f => ∀ b o, Calls (f b o) (fun _ => False)) ?_ ?_ b o
  · apply Lean.Order.admissible_pi; intro b
    apply Lean.Order.admissible_pi; intro o
    exact Lean.Order.admissible_apply
      (fun _ (g : Py.Dict String Py.Value → M (Py.Dict String Py.Value)) => Calls (g o) (fun _ => False)) b
      (Lean.Order.admissible_apply (fun _ (m : M (Py.Dict String Py.Value)) => Calls m (fun _ => False)) o
        (triple_admissible _ _ _))
  · intro f ih b o
    refine triple_seq (triple_forIn _ (fun kv st => ?_) _ _) fun _ => triple_pure _ trivial
    obtain ⟨k, v⟩ := kv
    simp only []
    split
    · refine triple_seq ?_ fun _ => triple_pure _ trivial
      refine triple_seq ?_ fun _ => triple_pure _ trivial
      refine triple_seq ?_ fun _ => triple_pure _ trivial
      exact triple_seq (triple_dict_getItem _ _ _) fun c1 =>
        triple_seq (quiet_dict quiet_value quiet_value v _ _) fun c2 =>
        triple_seq (quiet_dict quiet_string quiet_value c1 _ _) fun v3 =>
        triple_seq (quiet_dict quiet_string quiet_value _ _ _) fun v4 => ih v3 v4
    · exact triple_pure _ trivial

/-- Every key the overlay sets to a value that is not a table comes out of the extracted
`_deep_merge` with the overlay's value, whatever the base held. -/
theorem deep_merge_overlay_wins (b o : Py.Dict String Py.Value)
    (hnd : (o.entries.map (·.1)).Nodup) (k : String) (v : Py.Value) (hk : (k, v) ∈ o.entries)
    (hv : v.isa "dict" = false) :
    Triple (fun _ => True) (Py.«logic».«config».«_deep_merge» b o)
      (fun d => d.get? k = some v) (fun _ => True) := by
  rw [Py.«logic».«config».«_deep_merge».eq_1]
  simp only []
  let Inv : List (String × Py.Value) → Py.Dict String Py.Value → Prop := fun done st =>
    ∀ k v, (k, v) ∈ done → v.isa "dict" = false → st.get? k = some v
  refine triple_bind (Q := Inv o.entries) (triple_forIn_prefix _ o.items Inv ?_ _ (by simp [Inv]))
    fun d hd => triple_pure d (hd k v hk hv)
  intro done kv rest st hsplit hinv
  obtain ⟨k', v'⟩ := kv
  have hnot : ∀ x ∈ done, x.1 ≠ k' := by
    intro x hx he
    have : (o.entries.map (·.1)) = done.map (·.1) ++ k' :: rest.map (·.1) := by
      simp [Py.Dict.items] at hsplit; simp [← hsplit]
    rw [this] at hnd
    exact (List.nodup_append.mp hnd).2.2 _ (List.mem_map.mpr ⟨x, hx, rfl⟩) _ List.mem_cons_self he
  simp only []
  split
  · rename_i hc
    have hd : v'.isa "dict" = true := by simp at hc; exact hc.1
    refine triple_bind (Q := fun X => ∃ y, X = st.set k' y) ?_ fun X ⟨y, hy⟩ => triple_pure _ ?_
    · refine triple_bind (Q := fun _ => True) ?_ fun y _ => triple_pure _ ⟨y, rfl⟩
      refine triple_seq ?_ fun _ => triple_pure _ trivial
      exact triple_seq (triple_dict_getItem _ _ _) fun c1 =>
        triple_seq (quiet_dict quiet_value quiet_value v' _ _) fun c2 =>
        triple_seq (quiet_dict quiet_string quiet_value c1 _ _) fun v3 =>
        triple_seq (quiet_dict quiet_string quiet_value _ _ _) fun v4 =>
        triple_weaken (deep_merge_calls_nothing v3 v4) (fun _ h => h) (fun _ h => h.elim)
    · subst hy
      intro k2 v2 hm hv2
      rcases List.mem_append.mp hm with hm | hm
      · rw [Py.Dict.get?_set_other _ _ _ _ (hnot _ hm)]; exact hinv k2 v2 hm hv2
      · simp at hm; obtain ⟨rfl, rfl⟩ := hm; rw [hd] at hv2; cases hv2
  · refine triple_pure _ ?_
    intro k2 v2 hm hv2
    rcases List.mem_append.mp hm with hm | hm
    · rw [Py.Dict.get?_set_other _ _ _ _ (hnot _ hm)]; exact hinv k2 v2 hm hv2
    · simp at hm; obtain ⟨rfl, rfl⟩ := hm; exact Py.Dict.get?_set_self _ _ _

/-- DR-021.c3 on the extracted `_deep_merge`, the merge that layers the workspace's config over the
one found before: the repo-local file's value wins on any key both set (a value that is not a
nested table; tables merge key by key, by the same function), and the merge makes no outside call. -/
@[dr_claim "DR-021.c3"]
theorem extracted_overlay_value_wins (b o : Py.Dict String Py.Value)
    (hnd : (o.entries.map (·.1)).Nodup) :
    Calls (Py.«logic».«config».«_deep_merge» b o) (fun _ => False) ∧
    ∀ k v, (k, v) ∈ o.entries → v.isa "dict" = false →
      Triple (fun _ => True) (Py.«logic».«config».«_deep_merge» b o)
        (fun d => d.get? k = some v) (fun _ => True) :=
  ⟨deep_merge_calls_nothing b o, fun k v hk hv => deep_merge_overlay_wins b o hnd k v hk hv⟩

end AutoSE.DR.DR_021
