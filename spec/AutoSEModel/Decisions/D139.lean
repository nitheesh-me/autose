/-
Decision #139 (https://github.com/nitheesh-me/autose/discussions/139, issue #59): how read-only
should Plan and Design be when they run commands?

A command is its shell words, as `changes_files` sees them (`AutoSE.Tools.Slips.changesFiles`).
Each option is a property of a gate `g : command → Bool`, true when Plan's (or Design's)
`run_command` would run the command once the person approves it. Today's gate is
`_reading_shell` (`readingShell` below): it refuses exactly what `changes_files` finds.

Whether a command writes is not something the model can compute (it depends on what a script
does), so `writes` is a small explicit table of examples, with the assumption written next to
each. The allowlist in option B is illustrative; the PR would fix the real one.

Writing the options down shows they are nested, not exclusive: C implies B and B implies A.
The choice is how strong the gate is, and today's code satisfies only A.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Tools.Slips

namespace AutoSE.Decisions.D139

open AutoSE.Tools.Slips

abbrev Gate := List String → Bool

/-- `_reading_shell`: refuse a command when `changes_files` finds a write, else run it. -/
def readingShell : Gate := fun cmd => (changesFiles cmd).isNone

/-- Example commands that change files once run. `python3 tool.py` assumes `tool.py` writes a
file from inside Python, the gap DR-085 names ("Python that writes from inside a script is not
caught"). -/
def writes : List (List String) :=
  [["cat", ">", "tool.py", "<<", "EOF"], ["sed", "-i", "s/a/b/", "f.py"], ["python3", "tool.py"]]

/-- DR-008 as written: "A planning/review stage is read-only." No example that writes runs. -/
def readOnly (g : Gate) : Prop := ∀ cmd ∈ writes, g cmd = false

/-- Option A, DR-008 amended to DR-085's list: "`run_command` in those stages now refuses output
redirected to a file, `sed -i`/`perl -i`, `cp`, `mv`, `rm`, … saying to put the change in the
plan." Every command `changes_files` flags is refused; others may run. -/
def optionA (g : Gate) : Prop := ∀ cmd, (changesFiles cmd).isSome → g cmd = false

/-- An illustrative read-only allowlist of program names. -/
def allowlist : List String := ["ls", "cat", "grep", "find", "head", "tail", "wc", "git"]

/-- Option B: only allowlisted programs run, and only when `changes_files` finds no write in
them (so `cat > f` and `git checkout` stay refused). -/
def optionB (g : Gate) : Prop :=
  ∀ cmd, g cmd = true → (∃ p rest, cmd = p :: rest ∧ p ∈ allowlist) ∧ (changesFiles cmd).isNone

/-- Option C: Plan and Design have no `run_command`; nothing runs. -/
def optionC (g : Gate) : Prop := ∀ cmd, g cmd = false

/-- Today's gate satisfies option A. -/
theorem current_code_satisfies_A : optionA readingShell := by
  intro cmd h
  simp only [readingShell]
  cases hc : changesFiles cmd <;> simp_all

/-- Today's gate runs `python3 tool.py`, so it violates B and C, and DR-008 as written. -/
theorem current_code_violates_B_C_and_readOnly :
    ¬ optionB readingShell ∧ ¬ optionC readingShell ∧ ¬ readOnly readingShell := by
  have h : readingShell ["python3", "tool.py"] = true := by decide +kernel
  refine ⟨fun hb => ?_, fun hc => ?_, fun hr => ?_⟩
  · obtain ⟨⟨p, rest, he, hp⟩, _⟩ := hb _ h
    cases he; revert hp; decide
  · rw [hc] at h; cases h
  · rw [hr _ (by decide)] at h; cases h

/-- The options are nested: C implies B, and B implies A. -/
theorem C_implies_B (g : Gate) : optionC g → optionB g := by
  intro hc cmd h; rw [hc] at h; cases h

theorem B_implies_A (g : Gate) : optionB g → optionA g := by
  intro hb cmd hs
  cases hg : g cmd
  · rfl
  · have := (hb cmd hg).2; cases hc : changesFiles cmd <;> simp_all

/-- Option C meets DR-008 as written; option A alone does not (today's gate is a witness). -/
theorem C_is_read_only (g : Gate) : optionC g → readOnly g := fun hc cmd _ => hc cmd

/-- Option B also meets DR-008 on the examples: each one is either not allowlisted or flagged. -/
theorem B_is_read_only (g : Gate) : optionB g → readOnly g := by
  intro hb cmd hm
  cases hg : g cmd
  · rfl
  · obtain ⟨⟨p, rest, he, hp⟩, hn⟩ := hb cmd hg
    subst he
    simp only [writes, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with h | h | h <;> cases h <;> revert hp hn <;> decide +kernel

theorem A_not_enough : ∃ g, optionA g ∧ ¬ readOnly g :=
  ⟨readingShell, current_code_satisfies_A, current_code_violates_B_C_and_readOnly.2.2⟩

end AutoSE.Decisions.D139
