/-
The heap of the extracted Python (`World.heap`, `Py.alloc`, `Py.getAttr`, `Py.setAttr` in
`spec/PyExtracted/Prelude.lean`): `getattr` after `setattr` reads back what was set, `setattr` on
one object leaves every other as it was, and `alloc` gives a fresh object.
-/
import AutoSEModel.Py.Effects

namespace Py.Heap

open Py Py.Effects

/-- An object's attributes after `obj.attr = v`. -/
def setAttrs (attrs : List (String × Value)) (attr : String) (v : Value) : List (String × Value) :=
  if attrs.any (·.1 == attr) then attrs.map fun p => if p.1 == attr then (attr, v) else p
  else attrs ++ [(attr, v)]

theorem find_setAttrs (attrs : List (String × Value)) (attr : String) (v : Value) :
    (setAttrs attrs attr v).find? (·.1 == attr) = some (attr, v) := by
  unfold setAttrs
  split
  · rename_i h
    induction attrs with
    | nil => simp at h
    | cons p rest ih =>
      by_cases hp : p.1 = attr
      · simp [hp]
      · have hr : rest.any (·.1 == attr) = true := by simpa [hp] using h
        have hb : (p.1 == attr) = false := by simpa using hp
        simp only [List.map_cons, hb, Bool.false_eq_true, ite_false, List.find?_cons]
        rw [ih hr]
  · rename_i h
    simp only [List.any_eq_true, not_exists, not_and] at h
    rw [List.find?_append]
    have : attrs.find? (·.1 == attr) = none := by
      rw [List.find?_eq_none]; intro x hx; simpa using h x hx
    simp [this]

theorem find_setAttrs_other (attrs : List (String × Value)) (attr attr' : String) (v : Value)
    (hne : attr' ≠ attr) :
    ((setAttrs attrs attr v).find? (·.1 == attr')).map (·.2) = (attrs.find? (·.1 == attr')).map (·.2) := by
  unfold setAttrs
  split
  · rename_i hany
    clear hany
    congr 1
    induction attrs with
    | nil => rfl
    | cons p rest ih =>
      by_cases hp : p.1 = attr
      · have hb : (p.1 == attr) = true := by simpa using hp
        have h1 : (attr == attr') = false := by simpa using Ne.symm hne
        have h2 : (p.1 == attr') = false := by rw [hp]; exact h1
        simp only [List.map_cons, hb, ite_true, List.find?_cons, h1, h2]
        exact ih
      · have hb : (p.1 == attr) = false := by simpa using hp
        simp only [List.map_cons, hb, Bool.false_eq_true, ite_false, List.find?_cons]
        rw [ih]
  · rw [List.find?_append]
    cases attrs.find? (·.1 == attr') <;> simp [Ne.symm hne]

/-- `alloc cls`: a new object at the end of the heap, with no attributes. -/
theorem run_alloc (cls : String) (w : World) :
    Py.run (Py.alloc cls) w =
      some (.ok (.ref cls w.heap.size), { w with heap := w.heap.push ⟨cls, []⟩ }) := by
  unfold Py.alloc
  simp only [run_bind, run_get, run_set, run_pure]

/-- A `setattr` that succeeded: the object exists, and only its attribute changed. -/
theorem setAttr_ok {r : Value} {attr : String} {v : Value} {w w' : World} {u : Unit}
    (h : Py.run (Py.setAttr r attr v) w = some (.ok u, w')) :
    ∃ cls a o, r = .ref cls a ∧ w.heap[a]? = some o ∧
      w' = { w with heap := w.heap.set! a { o with attrs := setAttrs o.attrs attr v } } := by
  unfold Py.setAttr at h
  cases r
  all_goals first
    | (simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h)
    | skip
  rename_i cls a
  rw [run_bind, run_get] at h
  simp only at h
  split at h
  · rename_i o ho
    rw [run_set] at h; cases h
    exact ⟨cls, a, o, rfl, ho, rfl⟩
  · simp only [Py.builtinRaise, Py.raise, run_throw] at h; cases h

/-- `getattr(obj, attr)` on an object whose attributes have it. -/
theorem run_getAttr_of (cls : String) (a : Nat) (attr : String) (w : World) (o : Obj) (v : Value)
    (ho : w.heap[a]? = some o) (hv : o.attrs.find? (·.1 == attr) = some (attr, v)) :
    Py.run (Py.getAttr (.ref cls a) attr) w = some (.ok v, w) := by
  unfold Py.getAttr
  rw [run_bind, run_get]
  simp only [ho, hv, run_pure]

/-- `getattr` after `setattr` on the same object and attribute reads back what was set. -/
theorem getAttr_after_setAttr {r : Value} {attr : String} {v : Value} {w w' : World} {u : Unit}
    (h : Py.run (Py.setAttr r attr v) w = some (.ok u, w')) :
    Py.run (Py.getAttr r attr) w' = some (.ok v, w') := by
  obtain ⟨cls, a, o, rfl, ho, rfl⟩ := setAttr_ok h
  have ha : a < w.heap.size := by
    rcases Array.getElem?_eq_some_iff.mp ho with ⟨hlt, _⟩; exact hlt
  refine run_getAttr_of cls a attr _ { o with attrs := setAttrs o.attrs attr v } v ?_ (find_setAttrs _ _ _)
  simp [Array.set!, Array.setIfInBounds, ha]

/-- `setattr` on one object leaves every other object as it was. -/
theorem heap_other_after_setAttr {cls : String} {a b : Nat} {attr : String} {v : Value} {w w' : World}
    {u : Unit} (h : Py.run (Py.setAttr (.ref cls a) attr v) w = some (.ok u, w')) (hne : b ≠ a) :
    w'.heap[b]? = w.heap[b]? := by
  obtain ⟨cls', a', o, hr, _, rfl⟩ := setAttr_ok h
  cases hr
  simp [Array.set!, Array.setIfInBounds]
  split
  · rename_i hlt; exact Array.getElem?_set_ne hlt (Ne.symm hne)
  · rfl

/-- `alloc` gives an object no existing reference names, and leaves the others as they were. -/
theorem alloc_fresh (cls : String) (w : World) :
    ∀ b < w.heap.size, b ≠ w.heap.size ∧
      ({ w with heap := w.heap.push ⟨cls, []⟩ } : World).heap[b]? = w.heap[b]? := by
  intro b hb
  refine ⟨Nat.ne_of_lt hb, ?_⟩
  simp [Array.getElem?_push, Nat.ne_of_lt hb]
/-- A run that ends `obj.attr = v; return obj` and returned: that `setattr` ran last. -/
theorem bind_set_pure {m : M Value} {attr : String} {v : Value} {w w' : World} {j : Value}
    (h : Py.run (m >>= fun a => Py.setAttr a attr v >>= fun _ => pure a) w = some (.ok j, w')) :
    ∃ w1 u, Py.run (Py.setAttr j attr v) w1 = some (.ok u, w') := by
  rw [run_bind] at h
  cases e : Py.run m w with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨r, w1⟩ := p
    rw [e] at h
    cases r with
    | error ex => cases h
    | ok a =>
      simp only at h
      rw [run_bind] at h
      cases es : Py.run (Py.setAttr a attr v) w1 with
      | none => rw [es] at h; cases h
      | some q =>
        obtain ⟨r2, w2⟩ := q
        rw [es] at h
        cases r2 with
        | error ex => cases h
        | ok u =>
          simp only [run_pure] at h
          cases h
          exact ⟨w1, u, es⟩

end Py.Heap
