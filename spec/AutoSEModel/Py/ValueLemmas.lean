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

end Py
