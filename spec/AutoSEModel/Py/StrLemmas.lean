/-
Lemmas about the extracted Python's string operations (`Py.Str` in `spec/PyExtracted/Prelude.lean`),
proved from their definitions, for theorems that tie a rule to an extracted function.
-/
import PyExtracted.Prelude

namespace Py.Str

theorem len_ofList (k : List Char) : Py.Str.len (String.ofList k) = k.length := by
  simp [Py.Str.len]

/-- `s[-n:]`, `n ≥ 1`, for a string at least `n` long: its last `n` characters. -/
theorem slice_neg_tail (k : List Char) (n : Nat) (hn : 0 < n) (h : n ≤ k.length) :
    Py.Str.slice (String.ofList k) (some (-(n : Int))) none = String.ofList (k.drop (k.length - n)) := by
  simp only [Py.Str.slice, Py.sliceBounds, String.length_ofList, String.toList_ofList,
    Option.getD_some, Option.getD_none]
  have h1 : ¬ ((k.length : Int) < 0) := by omega
  have h2 : (-(n : Int)) < 0 := by omega
  simp only [h2, ↓reduceIte, h1]
  have e1 : max 0 (-(n : Int) + k.length) = ((k.length - n : Nat) : Int) := by omega
  have e2 : min (k.length : Int) k.length = k.length := by omega
  have e3 : max ((k.length - n : Nat) : Int) (k.length : Int) = k.length := by omega
  rw [e1, e2, e3, Int.toNat_natCast, Int.toNat_natCast]
  rw [List.take_of_length_le]
  simp

theorem truthy_ofList (k : List Char) : Py.truthy (String.ofList k) = !k.isEmpty := by
  cases k <;> simp [Py.truthy, Truthy.truthy]

theorem toList_singleton (c : Char) : (String.singleton c).toList = [c] := by simp

/-- `str.isalnum` of one character is `isalnumChar`. -/
theorem isalnum_singleton (c : Char) :
    Py.Str.isalnum (String.singleton c) = Py.Str.isalnumChar c := by
  simp [Py.Str.isalnum]

/-- `c in "-_"`, for one character `c`. -/
theorem contains_dash_underscore (c : Char) :
    Py.Str.contains "-_" (String.singleton c) = (c == '-' || c == '_') := by
  have h : (String.singleton c).isEmpty = false := by
    simp [String.ext_iff]
  simp [Py.Str.contains, Py.Str.contains.go, Py.Str.isPrefixOfList, h]

/-- `"".join(...)` of single characters is the string of those characters. -/
theorem join_empty_singletons (l : List Char) :
    Py.Str.join "" (l.map String.singleton) = String.ofList l := by
  have h : (String.toList ∘ String.singleton) = fun c => [c] := by funext c; simp
  simp only [Py.Str.join, String.toList_empty, List.map_map, h]
  congr 1
  induction l with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest' => simp_all [List.intercalate]

/-- `str.join` is `String.intercalate`. -/
theorem join_eq_intercalate (sep : String) (xs : List String) :
    Str.join sep xs = sep.intercalate xs := by
  rw [Str.join, ← String.toList_intercalate, String.ofList_toList]

/-- `s[:n]` has at most `n` characters. -/
theorem slice_prefix_length (s : String) (n : Nat) :
    (slice s none (some (n : Int))).length ≤ n := by
  simp only [slice, Py.sliceBounds, String.length_ofList, List.length_take, List.length_drop]
  split <;> simp <;> omega

/-- `rstrip` never lengthens. -/
theorem rstrip_length (s : String) : (rstrip s).length ≤ s.length := by
  simp only [rstrip, String.length_ofList, List.length_reverse]
  have : ∀ l : List Char, (l.dropWhile isSpaceChar).length ≤ l.length := by
    intro l; induction l with
    | nil => simp
    | cons c r ih => simp only [List.dropWhile_cons]; split <;> simp <;> omega
  have h := this s.toList.reverse
  rw [List.length_reverse, String.length_toList] at h
  exact h

end Py.Str
