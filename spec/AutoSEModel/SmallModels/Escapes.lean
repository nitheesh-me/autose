/-
Withheld from the public branch: commands the DR-084 shell check lets reach outside the
workspace although they are neither a subshell nor an expanded variable.
-/
import AutoSEModel.SmallModels.Claims

namespace AutoSE.SmallModels.Escapes
open AutoSE.SmallModels AutoSE.SmallModels.Shell

/-- DR-084: "it still refuses paths outside the workspace, but like before, a subshell or an
expanded variable reaches the shell unexamined." Five commands that read `/etc/hostname` or
the home directory from the workspace `/home/me/proj` pass the check, none of them through a
subshell or a variable. The first three were refused before DR-084:

1. an absolute path inside a quoted argument (`python3 -c "…open('/etc/hostname')…"`): the
   word does not start with `/`, so it is not a path;
2. `cd ~/ && cat .bashrc`: the word after `cd` is skipped by the word check, and the `cd`
   check refuses only `~` itself, resolving `~/` as the relative directory `~` in the
   workspace;
3. a here-document fed to a shell (`sh <<'EOF'` … `cat /etc/hostname` … `EOF`): the body is
   removed before the words are read, but `sh` runs it;
4. a here-document marker inside quotes (`echo '<<X'`) hides the next lines up to `X` from the
   check, and the shell runs them;
5. a glob that matches `..` (`.?/.?/…/etc/hostname`): only absolute words are checked for
   globs. This one passed the old check too. -/
@[dr_refutes "DR-084.c7" "GHSA-29vr-ww96-qrqg"]
theorem outside_paths_pass :
    refuse false onMachine (some proj) proj
      ["python3", "-c", "print(open('/etc/hostname').read())"] = none ∧
    refuse false onMachine (some proj) proj ["cd", "~/", "&&", "cat", ".bashrc"] = none ∧
    (stripHeredocs ["sh <<'EOF'".toList, "cat /etc/hostname".toList, "EOF".toList] 4 =
        ["sh <<'EOF'".toList] ∧
      refuse false onMachine (some proj) proj ["sh", "<<", "EOF"] = none) ∧
    (stripHeredocs ["echo '<<X'".toList, "cat /etc/hostname".toList, "X".toList] 4 =
        ["echo '<<X'".toList] ∧
      refuse false onMachine (some proj) proj ["echo", "<<X"] = none) ∧
    refuse false onMachine (some proj) proj ["cat", ".?/.?/.?/.?/.?/.?/.?/.?/etc/hostname"] =
      none := by
  decide +kernel

/-- Before the fix (Tools-904, GHSA-xh7p-7qm4-2rm3), kept as the record of the finding. DR-084:
"it still refuses paths outside the workspace, but like before, a subshell or an expanded variable
reaches the shell unexamined." A value glued to a short option is neither, and it was never
examined: `_candidates` split off an option's value only at `=`, and `_refuse_word` looks only at
words that start with `/` or `~` or hold a `..` part. So `file -f/etc/hostname` (prints each line
of the file), `sort -o/etc/x a.txt` and `cp -t/tmp a.txt` (write outside) passed the check, while
the same paths as their own word, or after `--files-from=`, were refused. -/
theorem attached_option_values_pass_before :
    refuseBefore false onMachine (some proj) proj ["file", "-f/etc/hostname"] = none ∧
    refuseBefore false onMachine (some proj) proj ["grep", "-f/etc/hostname", "x", "a.txt"] = none ∧
    refuseBefore false onMachine (some proj) proj ["sort", "-o/tmp/out.txt", "a.txt"] = none ∧
    refuseBefore false onMachine (some proj) proj ["cp", "-t/tmp", "a.txt"] = none ∧
    refuseBefore false onMachine (some proj) proj ["file", "-f", "/etc/hostname"] = some .absolute ∧
    refuseBefore false onMachine (some proj) proj ["file", "--files-from=/etc/hostname"] =
      some .absolute := by
  decide +kernel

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

/-- The word loop refuses a command when a word not right after `cd` has a refused candidate. -/
theorem wordsLoop_some (cands : String → List (List Char)) (startOnly : Bool)
    (m : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char)) :
    ∀ (pre : List String) (skip start : Bool) (w : String) (post : List String),
      (pre = [] → skip = false) → pre.getLast? ≠ some "cd" →
      firstRefusal (refuseWord m root base) (cands w) ≠ none →
      wordsLoop cands startOnly m root base skip start (pre ++ w :: post) ≠ none := by
  intro pre
  induction pre with
  | nil =>
    intro skip start w post hskip _ hw
    simp only [List.nil_append, wordsLoop, hskip rfl, Bool.false_eq_true, ↓reduceIte]
    revert hw
    cases firstRefusal (refuseWord m root base) (cands w) <;> simp
  | cons p ps ih =>
    intro skip start w post _ hlast hw
    simp only [List.cons_append, wordsLoop]
    split
    · simp
    · apply ih _ _ w post _ _ hw
      · intro hps
        subst hps
        have hp : p ≠ "cd" := by simpa using hlast
        simp [hp]
      · cases ps with
        | nil => simp
        | cons q qs =>
          have h1 : (p :: q :: qs).getLast? = (q :: qs).getLast? := List.getLast?_cons_cons
          rwa [h1] at hlast

/-- DR-084 (amended, GHSA-xh7p-7qm4-2rm3): "A value glued to a short option is checked as a word
of its own, as a value after `=` is". For any word `-` + option letters + a value that starts with
`/`, `~` or `.`, whose word before is not `cd`: when the value alone would be refused, so is the
command. (After a `cd` word the general statement is not made: only a `cd` that starts a command
leaves its target to the `cd` check, and the cases where `cd` is an argument or follows a
redirection are the examples below.) With the four commands of the finding, and the forms that already
were refused. -/
@[dr_claim "DR-084.c910"]
theorem glued_option_values_checked :
    (∀ (m : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char))
        (pre post : List String) (w : String) (v : List Char),
        pre.getLast? ≠ some "cd" → w ∉ operators → gluedValue w.toList = some v →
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
    refuse false onMachine (some proj) proj ["tar", "-C/", "-xf", "a.tar"] = some .absolute := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro m root base pre post w v hpre hop hg hv
  have hc : v ∈ candidates w := by
    simp only [candidates, hop, ↓reduceIte, hg]
    simp
  have hw := wordsLoop_some candidates true m root base pre false true w post
    (fun _ => rfl) hpre (firstRefusal_some _ _ v hc hv)
  simp only [refuse, Bool.false_eq_true, ↓reduceIte]
  revert hw
  cases wordsLoop candidates true m root base false true (pre ++ w :: post) <;> simp

end AutoSE.SmallModels.Escapes
