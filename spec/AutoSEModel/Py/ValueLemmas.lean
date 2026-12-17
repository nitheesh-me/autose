/-
Lemmas about the extracted Python's values (`Py.Value`, `Py.toValue`, `Py.fromValue` in
`spec/PyExtracted/Prelude.lean`), proved from their definitions.
-/
import PyExtracted.Prelude
import PyExtracted.Object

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

theorem Dict.set_contains_self {κ ν} [BEq κ] [LawfulBEq κ] (d : Py.Dict κ ν) (k : κ) (v : ν) :
    (d.set k v).contains k = true := by
  unfold Py.Dict.set Py.Dict.contains
  split
  · rename_i h
    simp only [List.any_eq_true] at h
    obtain ⟨e, he, hk⟩ := h
    simp only [List.any_map, List.any_eq_true, Function.comp]
    exact ⟨e, he, by split <;> simp_all⟩
  · simp

theorem Dict.set_contains_other {κ ν} [BEq κ] [LawfulBEq κ] (d : Py.Dict κ ν) (k k' : κ) (v : ν)
    (h : d.contains k' = true) : (d.set k v).contains k' = true := by
  unfold Py.Dict.set
  simp only [Py.Dict.contains, List.any_eq_true] at h ⊢
  obtain ⟨e, he, hk⟩ := h
  split
  · simp only [List.mem_map]
    by_cases hek : (e.1 == k) = true
    · refine ⟨(k, v), ⟨e, he, by simp [hek]⟩, ?_⟩
      simp at hek hk ⊢; rw [← hk, hek]
    · exact ⟨e, ⟨e, he, by simp [hek]⟩, hk⟩
  · exact ⟨e, List.mem_append_left _ he, hk⟩

/-- `dict(pairs)` holds every key of the pairs. -/
theorem Dict.ofList_contains {κ ν} [BEq κ] [LawfulBEq κ] (es : List (κ × ν)) (k : κ) (v : ν)
    (h : (k, v) ∈ es) : (Py.Dict.ofList es).contains k = true := by
  unfold Py.Dict.ofList
  suffices ∀ (d : Py.Dict κ ν), (d.contains k = true ∨ (k, v) ∈ es) →
      (es.foldl (fun d e => d.set e.1 e.2) d).contains k = true from this _ (Or.inr h)
  clear h
  induction es with
  | nil => intro d hd; simpa using hd
  | cons x rest ih =>
    intro d hd
    simp only [List.foldl_cons]
    apply ih
    rcases hd with hd | hd
    · exact Or.inl (Dict.set_contains_other d x.1 k x.2 hd)
    · rcases List.mem_cons.mp hd with e | e
      · subst e; exact Or.inl (Dict.set_contains_self d k v)
      · exact Or.inr e

/-- A list of string pairs, as Python hands one over: a list of 2-tuples of `str`. -/
def encodePairs (env : List (String × String)) : Value :=
  .list (env.map fun (a, b) => .tuple [.str a, .str b])

/-- Read back as `list[tuple[str, str]]`, it is the list it came from. -/
theorem fromValue_encodePairs (env : List (String × String)) :
    (Py.fromValue (encodePairs env) : Py.M (List (String × String))) = pure env := by
  induction env with
  | nil => rfl
  | cons x rest ih =>
    obtain ⟨a, b⟩ := x
    simp only [encodePairs, Py.fromValue, List.map_cons, List.mapM_cons] at ih ⊢
    rw [ih]
    rfl

/-- A list comprehension of one-element lists, flattened, is the `map`. -/
theorem flatten_singletons {α β} (f : α → β) (l : List α) :
    (l.map fun c => [f c]).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons x r ih => simp [ih]

/-- `any(f(c) for c in l)` over booleans as values is `List.any`. -/
theorem any_singletons_bool {α} (f : α → Bool) (l : List α) :
    (l.map fun c => [Py.toValue (f c)]).flatten.any Py.truthy = l.any f := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.flatten_cons, List.any_append, List.any_cons, List.any_nil,
      List.any_cons, ih]
    cases f x <;> rfl

theorem any_bool {α} (f : α → Bool) (l : List α) :
    (l.map fun c => Py.toValue (f c)).any Py.truthy = l.any f := by
  induction l with
  | nil => rfl
  | cons x r ih =>
    simp only [List.map_cons, List.any_cons, ih]
    cases f x <;> rfl

/-- `d[k] = v` then `d.get(k)`: `v`. -/
theorem Dict.get?_set_self {κ ν} [BEq κ] [LawfulBEq κ] (d : Dict κ ν) (k : κ) (v : ν) :
    (d.set k v).get? k = some v := by
  unfold Dict.set Dict.get?
  split
  · rename_i h
    simp only [Dict.contains, List.any_eq_true] at h
    obtain ⟨e, he, hk⟩ := h
    have : ∃ x ∈ d.entries.map (fun e => if e.1 == k then (k, v) else e), x.1 == k := by
      refine ⟨(k, v), List.mem_map.mpr ⟨e, he, by simp [hk]⟩, by simp⟩
    obtain ⟨x, hx⟩ := List.find?_isSome.mpr this |> Option.isSome_iff_exists.mp
    rw [hx]
    have h1 := List.find?_some hx
    have h2 := List.mem_of_find?_eq_some hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp h2
    split at h1 <;> simp_all
  · rename_i h
    simp only [Dict.contains, List.any_eq_true, not_exists, not_and] at h
    rw [List.find?_append]
    have : d.entries.find? (·.1 == k) = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using h x hx
    simp [this]

/-- `d[k] = v` leaves every other key as it was. -/
theorem Dict.get?_set_other {κ ν} [BEq κ] [LawfulBEq κ] (d : Dict κ ν) (k k' : κ) (v : ν)
    (hne : k' ≠ k) : (d.set k v).get? k' = d.get? k' := by
  unfold Dict.set Dict.get?
  split
  · congr 1
    induction d.entries with
    | nil => rfl
    | cons e rest ih =>
      by_cases h : e.1 = k
      · simp [h, Ne.symm hne, ih]
      · simp only at ih
        simp only [List.map_cons, h, beq_iff_eq, ite_false, List.find?_cons, ih]
  · rw [List.find?_append]
    cases d.entries.find? (·.1 == k') <;> simp [Ne.symm hne]

theorem Dict.set_mem {κ ν} [BEq κ] (d : Py.Dict κ ν) (k : κ) (v : ν) :
    ∀ e ∈ (d.set k v).entries, e ∈ d.entries ∨ e = (k, v) := by
  intro e he
  unfold Py.Dict.set at he
  split at he
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp he
    split
    · exact Or.inr rfl
    · exact Or.inl hy
  · rcases List.mem_append.mp he with h | h
    · exact Or.inl h
    · simp at h; exact Or.inr h

theorem Dict.set_length {κ ν} [BEq κ] (d : Py.Dict κ ν) (k : κ) (v : ν) :
    (d.set k v).entries.length ≤ d.entries.length + 1 := by
  unfold Py.Dict.set; split <;> simp

theorem Dict.foldl_set_mem {κ ν} [BEq κ] (es : List (κ × ν)) :
    ∀ (d : Py.Dict κ ν), ∀ e ∈ (es.foldl (fun d e => d.set e.1 e.2) d).entries,
      e ∈ d.entries ∨ e ∈ es := by
  induction es with
  | nil => intro d e he; exact Or.inl he
  | cons x rest ih =>
    intro d e he
    rcases ih (d.set x.1 x.2) e he with h | h
    · rcases Dict.set_mem d x.1 x.2 e h with h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
    · exact Or.inr (List.mem_cons_of_mem x h)

/-- Every entry of `dict(pairs)` is one of the pairs. -/
theorem Dict.ofList_mem {κ ν} [BEq κ] (es : List (κ × ν)) :
    ∀ e ∈ (Py.Dict.ofList es).entries, e ∈ es := by
  intro e he
  rcases Dict.foldl_set_mem es _ e he with h | h
  · simp [Py.Dict.empty] at h
  · exact h

theorem Dict.foldl_set_length {κ ν} [BEq κ] (es : List (κ × ν)) :
    ∀ (d : Py.Dict κ ν), (es.foldl (fun d e => d.set e.1 e.2) d).entries.length ≤
      d.entries.length + es.length := by
  induction es with
  | nil => intro d; simp
  | cons x rest ih =>
    intro d
    have := ih (d.set x.1 x.2)
    have := Dict.set_length d x.1 x.2
    simp; omega

/-- `dict(pairs)` has at most as many entries as pairs. -/
theorem Dict.ofList_length {κ ν} [BEq κ] (es : List (κ × ν)) :
    (Py.Dict.ofList es).entries.length ≤ es.length := by
  have := Dict.foldl_set_length es Py.Dict.empty
  simpa [Py.Dict.ofList, Py.Dict.empty] using this

/-- `xs[:n]` has at most `n` items. -/
theorem List.slice_length {α} (xs : List α) (n : Nat) :
    (Py.List.slice xs none (some (n : Int))).length ≤ n := by
  simp only [Py.List.slice, Py.sliceBounds, List.length_take, List.length_drop]
  split <;> simp <;> omega


/-- `==` on two lists of strings is pure: list equality, item by item. -/
theorem eq_list_string (xs ys : List String) : PyObject.__eq__ xs ys = (pure (xs == ys) : M Bool) := by
  unfold PyObject.__eq__
  simp only [Py.instPyObjectList]
  have aux : ∀ xs ys : List String, xs.length = ys.length →
      forIn (m := M) (xs.zip ys) ((none : Option Bool), ()) (fun x (_ : Option Bool × Unit) =>
          if (!(x.fst == x.snd)) = true then pure (ForInStep.done (some false, ()))
          else pure (ForInStep.yield (none, ())))
        = pure (if xs == ys then (none, ()) else (some false, ())) := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys <;> simp_all
    | cons a r ih =>
      intro ys h
      cases ys with
      | nil => simp at h
      | cons b s =>
        simp only [List.zip_cons_cons, List.forIn_cons]
        by_cases hab : a = b
        · subst hab; simp only [beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, pure_bind]
          rw [ih s (by simpa using h)]; simp
        · have : (a == b) = false := by simpa using hab
          simp [this]
  by_cases hl : xs.length = ys.length
  · simp only [hl, bne_self_eq_false, Bool.false_eq_true, ite_false, Py.eq_string, pure_bind]
    rw [aux xs ys hl]
    by_cases he : xs = ys
    · subst he; simp
    · have : (xs == ys) = false := by simpa using he
      simp [this]
  · have : (xs.length != ys.length) = true := by simpa using hl
    have hne : (xs == ys) = false := by
      simp only [beq_eq_false_iff_ne]; intro h; exact hl (h ▸ rfl)
    simp [this, hne]

end Py
