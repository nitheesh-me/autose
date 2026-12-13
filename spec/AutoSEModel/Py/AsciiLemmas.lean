/-
On ASCII characters the extracted Python's Unicode character predicates (`Py.Str` in
`spec/PyExtracted/Prelude.lean`, read from CPython's tables) agree with Lean's ASCII ones. Each is
decided once over the 128 ASCII characters, so proofs over concrete ASCII text can rewrite with
these instead of evaluating the tables.
-/
import PyExtracted.Prelude

namespace Py.Str

private theorem ascii_char {c : Char} (_h : c.toNat < 128) : c = Char.ofNat c.toNat := by
  simp

/-- `str.isalnum` agrees with `Char.isAlphanum` on ASCII. -/
theorem isalnumChar_ascii : ∀ c : Char, c.toNat < 128 → Py.Str.isalnumChar c = c.isAlphanum := by
  have all : ∀ n, n < 128 → Py.Str.isalnumChar (Char.ofNat n) = (Char.ofNat n).isAlphanum := by
    decide +kernel
  intro c h
  rw [ascii_char h]
  exact all _ h

/-- A Unicode decimal digit (`\d`, `str.isdecimal`) is `Char.isDigit` on ASCII. -/
theorem decimal_ascii : ∀ c : Char, c.toNat < 128 →
    Py.Str.inRanges Py.Unicode.decimalRanges c = c.isDigit := by
  have all : ∀ n, n < 128 →
      Py.Str.inRanges Py.Unicode.decimalRanges (Char.ofNat n) = (Char.ofNat n).isDigit := by
    decide +kernel
  intro c h
  rw [ascii_char h]
  exact all _ h

/-- `str.lower` of one ASCII character is `Char.toLower`. -/
theorem lower_char_ascii : ∀ c : Char, c.toNat < 128 →
    (Py.Str.mapChar Py.Unicode.lowerMap c).toList = [c.toLower] := by
  have all : ∀ n, n < 128 →
      (Py.Str.mapChar Py.Unicode.lowerMap (Char.ofNat n)).toList = [(Char.ofNat n).toLower] := by
    decide +kernel
  intro c h
  rw [ascii_char h]
  exact all _ h

end Py.Str

namespace Py.Str

/-- Every character Python counts as whitespace is at most U+3000. -/
theorem space_le (c : Char) (h : Py.Str.isSpaceChar c = true) : c.toNat ≤ 0x3000 := by
  refine Nat.le_of_not_lt fun hc => ?_
  have hne : ∀ x : Char, x.toNat ≤ 0x3000 → (c == x) = false := by
    intro x hx
    simp only [beq_eq_false_iff_ne]
    intro e; subst e; omega
  have hr : (c ≤ '\u200A') = False := by
    simp only [eq_iff_iff, iff_false]
    intro hle
    simp only [Char.le_def, UInt32.le_iff_toNat_le] at hle
    have : ('\u200A' : Char).val.toNat = 0x200A := by decide
    simp only [Char.toNat] at hc
    omega
  simp (disch := decide) only [Py.Str.isSpaceChar, hne, hr, decide_false, Bool.and_false,
    Bool.or_false] at h
  exact Bool.false_ne_true h

def SpaceBlocks (c : Char) : Prop :=
  Py.Str.isSpaceChar c = true → Py.Str.isalnumChar c = false ∧
    Py.Str.inRanges Py.Unicode.decimalRanges c = false ∧
    c ≠ '_' ∧ c ≠ 'D' ∧ c ≠ 'R' ∧ c ≠ '-'

instance (c : Char) : Decidable (SpaceBlocks c) := by unfold SpaceBlocks; infer_instance

private theorem spaceBlocks_0 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (0 + k)) := by
  decide +kernel

private theorem spaceBlocks_1024 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (1024 + k)) := by
  decide +kernel

private theorem spaceBlocks_2048 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (2048 + k)) := by
  decide +kernel

private theorem spaceBlocks_3072 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (3072 + k)) := by
  decide +kernel

private theorem spaceBlocks_4096 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (4096 + k)) := by
  decide +kernel

private theorem spaceBlocks_5120 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (5120 + k)) := by
  decide +kernel

private theorem spaceBlocks_6144 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (6144 + k)) := by
  decide +kernel

private theorem spaceBlocks_7168 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (7168 + k)) := by
  decide +kernel

private theorem spaceBlocks_8192 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (8192 + k)) := by
  decide +kernel

private theorem spaceBlocks_9216 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (9216 + k)) := by
  decide +kernel

private theorem spaceBlocks_10240 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (10240 + k)) := by
  decide +kernel

private theorem spaceBlocks_11264 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (11264 + k)) := by
  decide +kernel

private theorem spaceBlocks_12288 : ∀ k, k < 1024 → SpaceBlocks (Char.ofNat (12288 + k)) := by
  decide +kernel

/-- No whitespace character is a word character, a decimal digit, or one of `_`, `D`, `R`, `-`. -/
theorem space_blocks (c : Char) : SpaceBlocks c := by
  intro h
  have hb := space_le c h
  have e : c = Char.ofNat c.toNat := by simp
  rw [e] at h ⊢
  have key : ∀ n, n ≤ 0x3000 → SpaceBlocks (Char.ofNat n) := by
    intro n hn
    if h0 : n < 1024 then
      have := spaceBlocks_0 (n - 0) (by omega)
      rwa [show 0 + (n - 0) = n by omega] at this
    else if h1 : n < 2048 then
      have := spaceBlocks_1024 (n - 1024) (by omega)
      rwa [show 1024 + (n - 1024) = n by omega] at this
    else if h2 : n < 3072 then
      have := spaceBlocks_2048 (n - 2048) (by omega)
      rwa [show 2048 + (n - 2048) = n by omega] at this
    else if h3 : n < 4096 then
      have := spaceBlocks_3072 (n - 3072) (by omega)
      rwa [show 3072 + (n - 3072) = n by omega] at this
    else if h4 : n < 5120 then
      have := spaceBlocks_4096 (n - 4096) (by omega)
      rwa [show 4096 + (n - 4096) = n by omega] at this
    else if h5 : n < 6144 then
      have := spaceBlocks_5120 (n - 5120) (by omega)
      rwa [show 5120 + (n - 5120) = n by omega] at this
    else if h6 : n < 7168 then
      have := spaceBlocks_6144 (n - 6144) (by omega)
      rwa [show 6144 + (n - 6144) = n by omega] at this
    else if h7 : n < 8192 then
      have := spaceBlocks_7168 (n - 7168) (by omega)
      rwa [show 7168 + (n - 7168) = n by omega] at this
    else if h8 : n < 9216 then
      have := spaceBlocks_8192 (n - 8192) (by omega)
      rwa [show 8192 + (n - 8192) = n by omega] at this
    else if h9 : n < 10240 then
      have := spaceBlocks_9216 (n - 9216) (by omega)
      rwa [show 9216 + (n - 9216) = n by omega] at this
    else if h10 : n < 11264 then
      have := spaceBlocks_10240 (n - 10240) (by omega)
      rwa [show 10240 + (n - 10240) = n by omega] at this
    else if h11 : n < 12288 then
      have := spaceBlocks_11264 (n - 11264) (by omega)
      rwa [show 11264 + (n - 11264) = n by omega] at this
    else if h12 : n < 13312 then
      have := spaceBlocks_12288 (n - 12288) (by omega)
      rwa [show 12288 + (n - 12288) = n by omega] at this
    else exact absurd hn (by omega)
  exact key _ hb h

end Py.Str
