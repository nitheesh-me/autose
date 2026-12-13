/-
Decision #139 (https://github.com/nitheesh-me/autose/discussions/139, issue #59): how read-only
should Plan and Design be when they run commands?

**Decided: B** (fixed by the PR for #59). A command is its shell words, as `changes_files`
sees them (`AutoSE.Tools.Slips.changesFiles`). Each option is a property of a gate
`g : command → Bool`, true when Plan's (or Design's) `run_command` would run the command once
the person approves it. The gate before #59 (`readingShell` below) refused exactly what
`changes_files` found; the gate since (`decided`) runs only what `read_only_refusal` allows
(`AutoSE.Tools.ReadOnly`).

Whether a command writes is not something the model can compute (it depends on what a script
does), so `writes` is a small explicit table of examples, with the assumption written next to
each. Option B is stated over the allowlist as implemented.

Writing the options down showed they are nested: C implies B, and the decided gate keeps A
too. Before #59 the code satisfied only A; now it satisfies A and B.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Tools.ReadOnly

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

/-- The words of a command, joined back into its text (no word here needs quoting). -/
def text (cmd : List String) : List Char := (String.intercalate " " cmd).toList

/-- Option B, decided (#59): the command is split into simple commands at `|`, `||`, `&&` and
`;`, with nothing the shell would redirect, substitute or expand, and each simple command is an
allowlisted program that `_segment_refusal` accepts. -/
def optionB (g : Gate) : Prop :=
  ∀ cmd, g cmd = true → ∃ segs, AutoSE.Tools.ReadOnly.segments (text cmd) = .ok segs ∧
    ∀ seg ∈ segs, ∃ name args, seg = name :: args ∧ name ∈ AutoSE.Tools.ReadOnly.programs ∧
      AutoSE.Tools.ReadOnly.segmentRefusal seg = none

/-- Option C: Plan and Design have no `run_command`; nothing runs. -/
def optionC (g : Gate) : Prop := ∀ cmd, g cmd = false

/-- The gate since #59: `_reading_shell` still asks `changes_files` first (to word the
refusal), then runs only what `read_only_refusal` allows. -/
def decided : Gate := fun cmd => (changesFiles cmd).isNone && AutoSE.Tools.ReadOnly.runs true (text cmd)

/-- The gate before #59 satisfied option A. -/
theorem before_satisfies_A : optionA readingShell := by
  intro cmd h
  simp only [readingShell]
  cases hc : changesFiles cmd <;> simp_all

/-- The gate before #59 ran `python3 tool.py`, so it violated B, C and DR-008 as written. -/
theorem before_violates_B_C_and_readOnly :
    ¬ optionB readingShell ∧ ¬ optionC readingShell ∧ ¬ readOnly readingShell := by
  have h : readingShell ["python3", "tool.py"] = true := by decide +kernel
  refine ⟨fun hb => ?_, fun hc => ?_, fun hr => ?_⟩
  · obtain ⟨segs, hs, hall⟩ := hb _ h
    rw [show AutoSE.Tools.ReadOnly.segments (text ["python3", "tool.py"]) =
      .ok [["python3", "tool.py"]] from rfl] at hs
    cases hs
    obtain ⟨_, _, he, _, hr⟩ := hall _ (List.mem_singleton_self _)
    cases he; revert hr; decide +kernel
  · rw [hc] at h; cases h
  · rw [hr _ (by decide)] at h; cases h

/-- Today's gate satisfies option B (by `AutoSE.Tools.ReadOnly.runs_only_allowed`), and still A. -/
theorem current_code_satisfies_B : optionB decided := by
  intro cmd h
  simp only [decided, Bool.and_eq_true] at h
  exact (AutoSE.Tools.ReadOnly.runs_only_allowed true _ h.2).2

theorem current_code_satisfies_A : optionA decided := by
  intro cmd h
  simp only [decided]
  cases hc : changesFiles cmd <;> simp_all

/-- C implies B: a gate that runs nothing runs nothing unlisted. -/
theorem C_implies_B (g : Gate) : optionC g → optionB g := by
  intro hc cmd h; rw [hc] at h; cases h

/-- Option C meets DR-008 as written; option A alone does not (the gate before #59). -/
theorem C_is_read_only (g : Gate) : optionC g → readOnly g := fun hc cmd _ => hc cmd

/-- Option B meets DR-008 on the examples: each one lexes to a simple command, or a refusal,
that is not on the list. -/
theorem B_is_read_only (g : Gate) : optionB g → readOnly g := by
  intro hb cmd hm
  cases hg : g cmd
  · rfl
  · obtain ⟨segs, hs, hall⟩ := hb cmd hg
    simp only [writes, List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · rw [show AutoSE.Tools.ReadOnly.segments (text ["cat", ">", "tool.py", "<<", "EOF"]) =
          .error "a redirection" from rfl] at hs
      cases hs
    · rw [show AutoSE.Tools.ReadOnly.segments (text ["sed", "-i", "s/a/b/", "f.py"]) =
          .ok [["sed", "-i", "s/a/b/", "f.py"]] from rfl] at hs
      cases hs
      obtain ⟨_, _, he, hp, _⟩ := hall _ (List.mem_singleton_self _)
      cases he; revert hp; decide +kernel
    · rw [show AutoSE.Tools.ReadOnly.segments (text ["python3", "tool.py"]) =
          .ok [["python3", "tool.py"]] from rfl] at hs
      cases hs
      obtain ⟨_, _, he, _, hr⟩ := hall _ (List.mem_singleton_self _)
      cases he; revert hr; decide +kernel

/-- Today's gate meets DR-008 on the examples. -/
theorem current_code_read_only : readOnly decided :=
  B_is_read_only decided current_code_satisfies_B

theorem A_not_enough : ∃ g, optionA g ∧ ¬ readOnly g :=
  ⟨readingShell, before_satisfies_A, before_violates_B_C_and_readOnly.2.2⟩

/-- `_reading_shell`'s refusal of a command `changes_files` flags: what writes, and where the
change goes instead. -/
def changesMessage (stage found : String) : String :=
  "Refused: " ++ stage ++ " does not change files (" ++ found ++ "). " ++
    AutoSE.Tools.ReadOnly.whereText stage

/-- **DR-085.c29.** Plan's and Design's `run_command` (the gate `decided`, which asks
`changes_files` before `read_only_refusal`) refuses every command `changes_files` flags, among
them each kind the DR lists: output redirected to a file, `sed -i`/`perl -i`, `cp`, `mv`, `rm`,
`mkdir`, `touch`, `tee`, `patch` and a git subcommand that changes files; and Plan is told to
put the change in the plan. -/
@[dr_claim "DR-085.c29"]
theorem writes_refused_in_reading_stages :
    optionA decided ∧
    (∀ found, changesMessage "Plan" found =
      "Refused: Plan does not change files (" ++ found ++ "). " ++
        "Read and decide here; put the change in the plan and the next stage will make it.") ∧
    ([["echo", "x", ">", "a.py"], ["sed", "-i", "s/a/b/", "f.py"], ["perl", "-i", "-pe", "1", "f"],
      ["cp", "a", "b"], ["mv", "a", "b"], ["rm", "a"], ["mkdir", "d"], ["touch", "a"],
      ["tee", "a"], ["patch", "-p1"], ["git", "commit", "-m", "x"]].all
        fun cmd => (changesFiles cmd).isSome) = true :=
  ⟨current_code_satisfies_A, fun _ => rfl, by decide +kernel⟩

end AutoSE.Decisions.D139
