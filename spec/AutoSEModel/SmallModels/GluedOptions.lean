/-
A value glued to a short option is checked as a path (GHSA-xh7p-7qm4-2rm3).

`_candidates` used to split off an option's value only at `=`, so `file -f/etc/hostname`,
`sort -o/tmp/x a.txt` and `cp -t/tmp a.txt` passed the shell check. Now the value glued to a
short option is a candidate of its own, checked as any other word. The lemmas here (a word refused
on its own refuses the command) are also used by `SmallModels/ShellReads.lean`.
-/
import AutoSEModel.SmallModels.Claims

namespace AutoSE.SmallModels.GluedOptions
open AutoSE.SmallModels AutoSE.SmallModels.Shell

/-- What the word loop says of one word. -/
def here (m : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char))
    (w : String) : Option Refusal :=
  match firstRefusal (refuseWord m root base) (candidates w) with
  | some r => some r
  | none => refuseInner m root base w.toList

/-- `firstRefusal` finds a refusal whenever one candidate has one. -/
theorem firstRefusal_some (f : List Char → Option Refusal) (cs : List (List Char)) (c : List Char)
    (hc : c ∈ cs) (hf : f c ≠ none) : firstRefusal f cs ≠ none := by
  induction cs with
  | nil => cases hc
  | cons d ds ih =>
    simp only [firstRefusal]
    cases hd : f d with
    | some r => simp
    | none =>
      simp only
      rcases List.mem_cons.mp hc with rfl | hc
      · exact absurd hd hf
      · exact ih hc

/-- The word loop refuses a command when one of its words is refused on its own. -/
theorem wordsLoop_some (m : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) :
    ∀ (pre : List String) (w : String) (post : List String),
      here m root base w ≠ none → wordsLoop m root base (pre ++ w :: post) ≠ none := by
  intro pre
  induction pre with
  | nil =>
    intro w post hw
    simp only [List.nil_append, wordsLoop]
    simp only [here] at hw
    revert hw
    cases firstRefusal (refuseWord m root base) (candidates w) <;>
      cases refuseInner m root base w.toList <;> simp
  | cons p ps ih =>
    intro w post hw
    simp only [List.cons_append, wordsLoop]
    split
    · simp
    · exact ih w post hw

/-- The whole words-level check refuses a command when one of its words is refused on its own: by
a candidate (the word, an `=` value, a glued value) or by a piece inside it. -/
theorem refuse_some (m : List Char → Bool) (root : Option (List (List Char)))
    (base : List (List Char)) (pre post : List String) (w : String)
    (hw : here m root base w ≠ none) :
    refuse false m root base (pre ++ w :: post) ≠ none := by
  have h := wordsLoop_some m root base pre w post hw
  simp only [refuse, Bool.false_eq_true, ↓reduceIte]
  revert h
  cases wordsLoop m root base (pre ++ w :: post) <;> simp


/-- DR-084 (amended, GHSA-xh7p-7qm4-2rm3): "A value glued to a short option is checked as a word
of its own, as a value after `=` is". For any word `-` + option letters + a value that starts with
`/`, `~` or `.`, anywhere in a command (a `cd`'s target included): when the value alone would be
refused, so is the command. With the four commands of the finding, and the forms that already
were refused. -/
@[dr_claim "DR-084.c910"]
theorem glued_option_values_checked :
    (∀ (m : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char))
        (pre post : List String) (w : String) (v : List Char),
        w ∉ operators → gluedValue w.toList = some v →
        refuseWord m root base v ≠ none →
        refuse false m root base (pre ++ w :: post) ≠ none) ∧
    refuse false onMachine (some proj) proj ["file", "-f/etc/hostname"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["grep", "-f/etc/hostname", "x", "a.txt"] =
      some .absolute ∧
    refuse false onMachine (some proj) proj ["sort", "-o/tmp/out.txt", "a.txt"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["cp", "-t/tmp", "a.txt"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["grep", "-cf/etc/hostname", "a.txt"] =
      some .absolute ∧
    refuse false onMachine (some proj) proj ["tar", "-cf../x.tar", "."] = some .parent ∧
    refuse false onMachine (some proj) proj ["file", "-f~/x"] = some .home ∧
    refuse false onMachine (some proj) proj ["file", "-f", "/etc/hostname"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["ls", "-la", "-n5", "-I./inc"] = none ∧
    refuse false onMachine (some proj) proj ["grep", "cd", "-f/etc/hostname", "a.txt"] =
      some .absolute ∧
    refuse false onMachine (some proj) proj ["cut", "-d/", "-f2", "a.txt"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["cp", "-t/", "a.txt"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["sort", "<", "cd", "-o/tmp/x", "a.txt"] =
      some .absolute ∧
    refuse false onMachine (some proj) proj ["tar", "-C/", "-xf", "a.tar"] = some .absolute ∧
    refuse false onMachine (some proj) proj ["grep", "(", "cd", "-f/etc/hostname", "a.txt"] =
      some .absolute := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  intro m root base pre post w v hop hg hv
  apply refuse_some m root base pre post w
  have hc : v ∈ candidates w := by
    simp only [candidates, hop, ↓reduceIte, hg]
    simp
  have hf := firstRefusal_some _ _ v hc hv
  simp only [here]
  revert hf
  cases firstRefusal (refuseWord m root base) (candidates w) <;> simp

end AutoSE.SmallModels.GluedOptions
