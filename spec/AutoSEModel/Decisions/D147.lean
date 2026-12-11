/-
Decision #147 (https://github.com/nitheesh-me/autose/discussions/147, issue #26): should session
memory cap the size of one exchange, or should DR-004 stop promising it?

Each option is a property of a recorder `rec` with the shape of `SessionMemory.record`
(`AutoSE.AgentLoop.record`): an answer recorded into empty memory gives the exchanges kept.
`K` is the cap a PR would choose (in characters), and a cut answer carries a marker of at most
`marker` characters. A call's own `AgentMemory` is outside this file; with any option it would
still need C's wording.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.Decisions.D147

open AutoSE.AgentLoop

abbrev Recorder := String → List (String × String)

/-- Today's recorder, with the default bounds. -/
def today : Recorder := fun answer => (record {} [] "p" answer {}).1.exchanges

/-- The longest marker a cut answer carries ("[… 4.2 MB cut]"). -/
def marker : Nat := 20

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

/-- Today's recorder satisfies C (see `session_memory_unbounded`). -/
theorem current_code_satisfies_C : optionC today := by
  intro answer; simp [today, record, rebound]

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

/-- So today's recorder meets neither A nor B, for any cap. -/
theorem current_code_violates_A_B (K : Nat) : ¬ optionA K today ∧ ¬ optionB K today :=
  ⟨fun h => A_conflicts_C K today h current_code_satisfies_C,
   fun h => B_conflicts_C K today h current_code_satisfies_C⟩

end AutoSE.Decisions.D147
