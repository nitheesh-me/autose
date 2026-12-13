/-
Lemmas about the extracted Python's values (`Py.Value`, `Py.toValue`, `Py.fromValue` in
`spec/PyExtracted/Prelude.lean`), proved from their definitions.
-/
import PyExtracted.Prelude

namespace Py

/-- A `dict[str, Any]` read back as a `dict[Any, Any]`: its entries, keys as `str` values. -/
theorem fromValue_toValue_dict (d : Py.Dict String Py.Value) :
    (Py.fromValue (Py.toValue d) : Py.M (Py.Dict Py.Value Py.Value)) =
      pure ⟨d.entries.map fun (k, v) => (Py.Value.str k, v)⟩ := by
  obtain ⟨es⟩ := d
  show (Py.fromValue (Py.Value.dict (es.map fun (k, v) => (Py.toValue k, Py.toValue v))) :
    Py.M (Py.Dict Py.Value Py.Value)) = _
  simp only [Py.fromValue]
  have e : ((fun x => pure (x.fst, x.snd)) ∘ fun x : String × Py.Value => (Py.Value.str x.fst, x.snd)) =
      fun x => (pure (Py.Value.str x.fst, x.snd) : Py.M (Py.Value × Py.Value)) := by
    funext x; rfl
  simp [Py.toValue, e, List.mapM_pure]

/-- `d[k] = v` keeps a property every key has, when the new key has it. -/
theorem Dict.set_keys {κ ν} [BEq κ] (d : Py.Dict κ ν) (k : κ) (v : ν) (p : κ → Prop)
    (hd : ∀ e ∈ d.entries, p e.1) (hk : p k) : ∀ e ∈ (d.set k v).entries, p e.1 := by
  unfold Py.Dict.set
  split
  · intro e he
    simp only [List.mem_map] at he
    obtain ⟨e0, h0, rfl⟩ := he
    split
    · exact hk
    · exact hd e0 h0
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact hd e h
    · simp at h; subst h; exact hk

/-- `dict(pairs)`: every key comes from the pairs. -/
theorem Dict.ofList_keys {κ ν} [BEq κ] (es : List (κ × ν)) (p : κ → Prop) (h : ∀ e ∈ es, p e.1) :
    ∀ e ∈ (Py.Dict.ofList es).entries, p e.1 := by
  unfold Py.Dict.ofList
  suffices ∀ (d : Py.Dict κ ν), (∀ e ∈ d.entries, p e.1) →
      ∀ e ∈ (es.foldl (fun d e => d.set e.1 e.2) d).entries, p e.1 from this _ (by simp [Py.Dict.empty])
  induction es with
  | nil => intro d hd; simpa using hd
  | cons x rest ih =>
    intro d hd
    simp only [List.foldl_cons]
    exact ih (fun e he => h e (List.mem_cons_of_mem _ he)) _
      (Dict.set_keys d x.1 x.2 p hd (h x List.mem_cons_self))

end Py
