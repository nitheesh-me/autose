/-
The cost of DR-084's runaway check while a reply streams (Providers-901, GHSA-8jv9-hgv7-c8wm,
fixed: see "After the fix" below).

`OpenAICompatibleChatModel.stream` and `OllamaChatModel.stream` call `_stop_if_repeating` after
every chunk, and `_RepetitionCheck.repeating` starts with `sum(len(part) for part in parts)` over
every part the reply has received so far. A reply sent as `n` chunks therefore costs
`1 + 2 + ... + n` steps before any check is due, which is quadratic in `n`.

A cost model in the style of the `Costed` writer monad (a value and the steps taken to compute
it): kept local to this file so that it never clashes with a shared cost library. One step is
one part summed, or one character copied when the window is joined. Whether the window
compresses is not modelled: it decides what `repeating` returns, not what it costs to get there.
-/
import AutoSEModel.Trace

namespace AutoSE.Providers.StreamCost

/-- A result and the steps spent computing it. -/
structure Costed (α : Type) where
  val : α
  cost : Nat

/-- `_REPEAT_WINDOW` and `_REPEAT_CHECK_EVERY`. -/
def window : Nat := 1500
def every : Nat := 300

/-- `sum(len(part) for part in parts)`: one step per part. -/
def writtenC (parts : List Nat) : Costed Nat := ⟨parts.sum, parts.length⟩

/-- `_RepetitionCheck.repeating` before the fix, with the parts given by their lengths. Returns
the new `_checked_at`. When a check is due, `"".join(parts)` copies every character written so
far. -/
def repeatingC (parts : List Nat) (checkedAt : Nat) : Costed Nat :=
  let w := writtenC parts
  if w.val < window ∨ w.val - checkedAt < every then ⟨checkedAt, w.cost⟩
  else ⟨w.val, w.cost + w.val⟩

/-- A reply streamed as chunks of the given lengths, each one appended as a part and followed
by a check, as `stream` does. -/
def streamC : List Nat → List Nat → Nat → Costed Unit
  | [], _, _ => ⟨(), 0⟩
  | c :: cs, parts, checkedAt =>
    let r := repeatingC (parts ++ [c]) checkedAt
    ⟨(), r.cost + (streamC cs (parts ++ [c]) r.val).cost⟩

theorem repeatingC_cost_ge (parts : List Nat) (checkedAt : Nat) :
    parts.length ≤ (repeatingC parts checkedAt).cost := by
  simp only [repeatingC, writtenC]
  by_cases h : parts.sum < window ∨ parts.sum - checkedAt < every <;> simp [h]

theorem stream_cost_ge :
    ∀ (n : Nat) (parts : List Nat) (checkedAt : Nat),
      2 * (n * parts.length) + n * (n + 1) ≤ 2 * (streamC (List.replicate n 1) parts checkedAt).cost
  | 0, _, _ => by simp [streamC]
  | n + 1, parts, checkedAt => by
    rw [List.replicate_succ]
    simp only [streamC]
    have h1 := repeatingC_cost_ge (parts ++ [1]) checkedAt
    have ih := stream_cost_ge n (parts ++ [1]) (repeatingC (parts ++ [1]) checkedAt).val
    simp only [List.length_append, List.length_cons, List.length_nil] at h1 ih
    generalize (repeatingC (parts ++ [1]) checkedAt).cost = a at *
    generalize (streamC (List.replicate n 1) (parts ++ [1])
      (repeatingC (parts ++ [1]) checkedAt).val).cost = b at *
    generalize parts.length = L at *
    have e1 : (n + 1) * L = n * L + L := Nat.succ_mul n L
    have e2 : n * (L + (0 + 1)) = n * L + n := by simp [Nat.mul_add]
    have e3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [e1, e3]
    rw [e2] at ih
    omega

/-- `n` one-character chunks cost at least `n * (n + 1) / 2` steps. -/
theorem one_char_chunks_quadratic (n : Nat) :
    n * (n + 1) ≤ 2 * (streamC (List.replicate n 1) [] 0).cost := by
  have := stream_cost_ge n [] 0
  simpa using this

/-- Before the fix, DR-084.c901 ("the latest 1,500 characters of text and tool arguments", read
as a bound) did not hold: every call summed every part so far, and every check that was due
joined the whole reply. No linear bound `c * n + d` held for `n` one-character chunks. Kept,
untagged, as the record of GHSA-8jv9-hgv7-c8wm; `repeat_check_linear` below is the claim now. -/
theorem repeat_check_not_linear :
    ¬ ∃ c d : Nat, ∀ n : Nat, (streamC (List.replicate n 1) [] 0).cost ≤ c * n + d := by
  intro ⟨c, d, h⟩
  let n := 2 * (c + d + 1)
  have h1 := one_char_chunks_quadratic n
  have h2 := h n
  have h3 : n * (2 * c + 2 * d + 2) ≤ n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have e : n * (2 * c + 2 * d + 2) = 2 * (c * n) + 2 * (d * n) + 2 * n := by
    simp only [Nat.mul_add, Nat.mul_comm n c, Nat.mul_comm n d, Nat.mul_left_comm n 2]; omega
  have hd : d ≤ d * n := Nat.le_mul_of_pos_right d (by omega)
  omega

/-! ## After the fix: a running count and bounded tails -/

/-- At most this many parts are kept in order for the check (`_RepetitionCheck._recent`): a
part joins when it is first written to, and the oldest leaves once the later ones hold a whole
window, so each one kept holds at least one character of it. -/
def kept : Nat := window + 1  -- at most `window`, in fact; a bound is all that is needed

/-- `_RepetitionCheck.repeating` after the fix. The readers keep the count as they write
(`_wrote`), so deciding whether a check is due is one step. A check that is due walks the kept
parts from the end (`_last_chars`, at most `kept` of them) and joins their tails until it has a
window, at most three windows of text, then compresses one window. Returns the new
`_checked_at`. -/
@[py_mirror "logic.inference.openai_compatible._RepetitionCheck.repeating"]
def repeatingNewC (written checkedAt : Nat) : Costed Nat :=
  if written < window ∨ written - checkedAt < every then ⟨checkedAt, 1⟩
  else ⟨written, 1 + kept + 4 * window⟩

/-- `_RepetitionCheck._wrote` after the fix: the chunk is added to its part's tail
(`_Tail.add`: the chunk and a copy of at most twice the window), and a part written to for the
first time is put in order among the kept ones (a list of at most `kept`). Each part leaves that
list at most once, so the cost of taking it out (again at most `kept`) is charged here, to the
chunk that put it in. -/
@[py_mirror "logic.inference.openai_compatible._RepetitionCheck._wrote"]
def wroteNewC (c : Nat) : Costed Unit := ⟨(), (2 * window + c) + 2 * kept⟩

/-- A reply streamed as pieces of the given lengths, after the fix: each piece (a content delta, or
one call's argument delta; one SSE or NDJSON chunk may carry several) is written, then checked. -/
def streamNewC : List Nat → Nat → Nat → Costed Unit
  | [], _, _ => ⟨(), 0⟩
  | c :: cs, written, checkedAt =>
    let r := repeatingNewC (written + c) checkedAt
    ⟨(), (wroteNewC c).cost + r.cost + (streamNewC cs (written + c) r.val).cost⟩

/-- The most one chunk can cost, besides its own characters. -/
def perChunk : Nat := 2 * window + 2 * kept + 1 + kept + 4 * window

theorem repeatingNewC_cost_le (written checkedAt : Nat) :
    (repeatingNewC written checkedAt).cost ≤ 1 + kept + 4 * window := by
  simp only [repeatingNewC]
  by_cases h : written < window ∨ written - checkedAt < every <;> simp [h] <;> omega

theorem stream_new_le :
    ∀ (chunks : List Nat) (written checkedAt : Nat),
      (streamNewC chunks written checkedAt).cost ≤ perChunk * chunks.length + chunks.sum
  | [], _, _ => by simp [streamNewC]
  | c :: cs, written, checkedAt => by
    simp only [streamNewC, wroteNewC, perChunk, List.length_cons, List.sum_cons]
    have h1 := repeatingNewC_cost_le (written + c) checkedAt
    have ih := stream_new_le cs (written + c) (repeatingNewC (written + c) checkedAt).val
    simp only [perChunk] at ih
    rw [Nat.mul_succ]
    omega

/-- **Proves DR-084.c901** ("the latest 1,500 characters of text and tool arguments", read as a
bound) after the fix: a reply written as `n` pieces (content deltas and call argument deltas)
and `m` characters costs at most `perChunk * n + m`
steps (`perChunk` is about 13,500), however long the reply and however many tool calls it opens.
The bound holds of the costs written into `wroteNewC` and `repeatingNewC`, which are read off
the code; it is the code's tests (`tests/test_stream_check_cost.py`) that check the code keeps
to them. -/
@[dr_claim "DR-084.c901"]
theorem repeat_check_linear (chunks : List Nat) :
    (streamNewC chunks 0 0).cost ≤ perChunk * chunks.length + chunks.sum :=
  stream_new_le chunks 0 0

end AutoSE.Providers.StreamCost
