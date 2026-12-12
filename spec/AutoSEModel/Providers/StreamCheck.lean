/-
The cost of DR-084's runaway check while a reply streams (GHSA-8jv9-hgv7-c8wm).

`OpenAICompatibleChatModel.stream` and `OllamaChatModel.stream` call `_stop_if_repeating` after
every chunk. The readers keep a running count of what they write and a bounded tail of each
part, so a chunk costs a bounded number of steps besides its own characters, however long the
reply.

A cost model in the style of the `Costed` writer monad (a value and the steps taken to compute
it): kept local to this file so that it never clashes with a shared cost library. Whether the
window compresses is not modelled: it decides what `repeating` returns, not what it costs to
get there.
-/
import AutoSEModel.Trace

namespace AutoSE.Providers.StreamCheck

/-- A result and the steps spent computing it. -/
structure Costed (α : Type) where
  val : α
  cost : Nat

/-- `_REPEAT_WINDOW` and `_REPEAT_CHECK_EVERY`. -/
def window : Nat := 1500
def every : Nat := 300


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

end AutoSE.Providers.StreamCheck
