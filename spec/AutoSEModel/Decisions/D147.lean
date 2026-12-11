/-
Decision #147 (https://github.com/nitheesh-me/autose/discussions/147, issue #26): should session
memory cap the size of one exchange, or should DR-004 stop promising it?

Each option is a property of a recorder `rec` with the shape of `SessionMemory.record`
(`AutoSE.AgentLoop.record`): an answer recorded into empty memory gives the exchanges kept.
`K` is the cap a PR would choose (in characters), and a cut answer carries a marker of at most
`marker` characters. A call's own `AgentMemory` is outside this file; with any option it would
still need C's wording.

Decided: A (implemented for #26, cap 100,000). `today` is the recorder since then and meets A;
`before` is the recorder #26 reported, which met C.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.Decisions.D147

open AutoSE.AgentLoop

abbrev Recorder := String → List (String × String)

/-- The recorder before #26: no exchange cap (what `max_exchange_chars: -1` still gives). -/
def before : Recorder := fun answer => (record { maxExchange := none } [] "p" answer {}).1.exchanges

/-- Today's recorder, with the default bounds (100,000 characters per stored answer). -/
def today : Recorder := fun answer => (record {} [] "p" answer {}).1.exchanges

/-- The marker a cut answer carries at the default cap ("[… cut from the stored copy at 100,000
characters]"), the longest one any option here needs. -/
def marker : Nat := (cutMarker 100000).length

/-- Option A: an answer longer than `K` is kept, cut to `K` characters plus a marker. -/
def optionA (K : Nat) (rec : Recorder) : Prop :=
  ∀ answer, ∃ kept, rec answer = [("p", kept)] ∧ kept.length ≤ K + marker

/-- Option B: an answer longer than `K` is refused (not recorded, and the person is told);
a shorter one is kept whole. -/
def optionB (K : Nat) (rec : Recorder) : Prop :=
  ∀ answer, (answer.length > K → rec answer = []) ∧ (answer.length ≤ K → rec answer = [("p", answer)])

/-- Option C, DR-004 amended: what is bounded is the exchange count and the summary, not one
exchange; an answer of any size is kept whole. DR-004.c3 as written ("Every scope has a hard
cap") is A or B. -/
def optionC (rec : Recorder) : Prop := ∀ answer, rec answer = [("p", answer)]

/-- The recorder before #26 satisfied C (see `session_memory_unbounded_before`). -/
theorem before_satisfies_C : optionC before := by
  intro answer; simp [before, record, rebound, cutText]

/-- An answer one character too long for both A and B. -/
def long (K : Nat) : String := String.ofList (List.replicate (K + marker + 1) 'x')

theorem long_length (K : Nat) : (long K).length = K + marker + 1 := by simp [long]

/-- The three options conflict pairwise, for any cap `K`. -/
theorem A_conflicts_C (K : Nat) (rec : Recorder) : optionA K rec → optionC rec → False := by
  intro ha hc
  obtain ⟨kept, h, hl⟩ := ha (long K)
  rw [hc] at h
  have : long K = kept := by injection h with h; injection h
  rw [← this, long_length] at hl; omega

theorem B_conflicts_C (K : Nat) (rec : Recorder) : optionB K rec → optionC rec → False := by
  intro hb hc
  have := (hb (long K)).1 (by rw [long_length]; omega)
  rw [hc] at this; cases this

theorem A_conflicts_B (K : Nat) (rec : Recorder) : optionA K rec → optionB K rec → False := by
  intro ha hb
  obtain ⟨kept, h, _⟩ := ha (long K)
  rw [(hb (long K)).1 (by rw [long_length]; omega)] at h; cases h

/-- So that recorder met neither A nor B, for any cap. -/
theorem before_violates_A_B (K : Nat) : ¬ optionA K before ∧ ¬ optionB K before :=
  ⟨fun h => A_conflicts_C K before h before_satisfies_C,
   fun h => B_conflicts_C K before h before_satisfies_C⟩

/-- The decision, met: today's recorder is option A at 100,000 characters. -/
theorem today_meets_A : optionA 100000 today := by
  intro answer
  refine ⟨cutText (some 100000) answer, ?_, cutText_length_le 100000 answer⟩
  have hp : cutText (some 100000) "p" = "p" := by decide
  simp [today, record, rebound, hp]

end AutoSE.Decisions.D147
