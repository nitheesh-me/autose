/-
A value glued to a short option is checked as a path (GHSA-xh7p-7qm4-2rm3).

`_candidates` used to split off an option's value only at `=`, so `file -f/etc/hostname`,
`sort -o/tmp/x a.txt` and `cp -t/tmp a.txt` passed the shell check. Now the value glued to a
short option is a candidate of its own, checked as any other word.
-/
import AutoSEModel.SmallModels.Claims

namespace AutoSE.SmallModels.GluedOptions
open AutoSE.SmallModels AutoSE.SmallModels.Shell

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

/-- The word loop refuses a command when one of its words has a refused candidate. -/
theorem wordsLoop_some (cands : String → List (List Char)) (m : List Char → Bool)
    (root : Option (List (List Char))) (base : List (List Char)) :
    ∀ (pre : List String) (w : String) (post : List String),
      firstRefusal (refuseWord m root base) (cands w) ≠ none →
      wordsLoop cands m root base (pre ++ w :: post) ≠ none := by
  intro pre
  induction pre with
  | nil =>
    intro w post hw
    simp only [List.nil_append, wordsLoop]
    revert hw
    cases firstRefusal (refuseWord m root base) (cands w) <;> simp
  | cons p ps ih =>
    intro w post hw
    simp only [List.cons_append, wordsLoop]
    split
    · simp
    · exact ih w post hw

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
  have hc : v ∈ candidates w := by
    simp only [candidates, hop, ↓reduceIte, hg]
    simp
  have hw := wordsLoop_some candidates m root base pre w post (firstRefusal_some _ _ v hc hv)
  simp only [refuse, Bool.false_eq_true, ↓reduceIte]
  revert hw
  cases wordsLoop candidates m root base (pre ++ w :: post) <;> simp

end AutoSE.SmallModels.GluedOptions
