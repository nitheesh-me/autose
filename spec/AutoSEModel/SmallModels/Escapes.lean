/-
Withheld from the public branch until the advisories are published: commands the DR-084 shell
check let reach outside the workspace although they are neither a subshell nor an expanded
variable (GHSA-29vr-ww96-qrqg, GHSA-xh7p-7qm4-2rm3), and the proofs that the check now refuses
them.
-/
import AutoSEModel.SmallModels.Claims
import AutoSEModel.SmallModels.ShellBefore

namespace AutoSE.SmallModels.Escapes
open AutoSE.SmallModels AutoSE.SmallModels.Shell

/-! ## Before the fixes, kept as the record of the findings -/

section Before
open AutoSE.SmallModels.ShellBefore

/-- Before GHSA-29vr-ww96-qrqg. DR-084: "it still refuses paths outside the workspace, but like
before, a subshell or an expanded variable reaches the shell unexamined." Five commands that
read `/etc/hostname` or the home directory from the workspace `/home/me/proj` passed the check,
none of them through a subshell or a variable. The first three were refused before DR-084:

1. an absolute path inside a quoted argument (`python3 -c "…open('/etc/hostname')…"`): the
   word does not start with `/`, so it was not a path;
2. `cd ~/ && cat .bashrc`: the word after `cd` is skipped by the word check, and the `cd`
   check refused only `~` itself, resolving `~/` as the relative directory `~` in the
   workspace;
3. a here-document fed to a shell (`sh <<'EOF'` … `cat /etc/hostname` … `EOF`): the body was
   removed before the words were read, but `sh` runs it;
4. a here-document marker inside quotes (`echo '<<X'`) hid the next lines up to `X` from the
   check, and the shell runs them;
5. a glob that matches `..` (`.?/.?/…/etc/hostname`): only absolute words were checked for
   globs. This one passed the check before DR-084 too. -/
theorem outside_paths_pass_before :
    ShellBefore.refuse false onMachine (some proj) proj
      ["python3", "-c", "print(open('/etc/hostname').read())"] = none ∧
    ShellBefore.refuse false onMachine (some proj) proj ["cd", "~/", "&&", "cat", ".bashrc"] =
      none ∧
    (stripHeredocs ["sh <<'EOF'".toList, "cat /etc/hostname".toList, "EOF".toList] 4 =
        ["sh <<'EOF'".toList] ∧
      ShellBefore.refuse false onMachine (some proj) proj ["sh", "<<", "EOF"] = none) ∧
    (stripHeredocs ["echo '<<X'".toList, "cat /etc/hostname".toList, "X".toList] 4 =
        ["echo '<<X'".toList] ∧
      ShellBefore.refuse false onMachine (some proj) proj ["echo", "<<X"] = none) ∧
    ShellBefore.refuse false onMachine (some proj) proj
      ["cat", ".?/.?/.?/.?/.?/.?/.?/.?/etc/hostname"] = none := by
  decide +kernel

/-- Before GHSA-xh7p-7qm4-2rm3 (Tools-904). A value glued to a short option was never examined:
`_candidates` split off an option's value only at `=`, and `_refuse_word` looks only at words
that start with `/` or `~` or hold a `..` part. So `file -f/etc/hostname` (prints each line of
the file), `sort -o/etc/x a.txt` and `cp -t/tmp a.txt` (write outside) passed the check, while
the same paths as their own word, or after `--files-from=`, were refused. -/
theorem attached_option_values_pass_before :
    refuseBefore false onMachine (some proj) proj ["file", "-f/etc/hostname"] = none ∧
    refuseBefore false onMachine (some proj) proj ["grep", "-f/etc/hostname", "x", "a.txt"] =
      none ∧
    refuseBefore false onMachine (some proj) proj ["sort", "-o/tmp/out.txt", "a.txt"] = none ∧
    refuseBefore false onMachine (some proj) proj ["cp", "-t/tmp", "a.txt"] = none ∧
    refuseBefore false onMachine (some proj) proj ["file", "-f", "/etc/hostname"] =
      some .absolute ∧
    refuseBefore false onMachine (some proj) proj ["file", "--files-from=/etc/hostname"] =
      some .absolute := by
  decide +kernel

end Before

/-! ## The word loop refuses what one word's candidates or pieces reach -/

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

/-! ## GHSA-xh7p-7qm4-2rm3: values glued to short options -/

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

/-! ## GHSA-29vr-ww96-qrqg -/

/-- A `_shell_words` oracle from the table the differential test records for a command. -/
def table (rows : List (String × List String)) (t : List Char) : List String :=
  ((rows.find? fun r => r.1.toList == t).map (·.2)).getD []

def noHome : List Char → Bool := fun _ => false

/-- `refuse_escaping_command(command, root=/home/me/proj)` with the words `shlex` gives. -/
def check (rows : List (String × List String)) (command : String) : Option Refusal :=
  refuseCommand (table rows) noHome onMachine (some proj) proj 5 command.toList

/-- DR-084 (amended, GHSA-29vr-ww96-qrqg): "A path inside a quoted argument, or in a here-document
that a program other than a shell reads, is checked too, piece by piece, as a word is". For any
word: a piece inside it that would be refused as a word (and is not led by `~`, nor slashes only)
makes the command refused, when its candidates are not refused first. With the advisory's quoted
read, a Python here-document's read, and the pieces that are not paths. -/
@[dr_claim "DR-084.c911"]
theorem inner_pieces_checked :
    (∀ (m : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char))
        (pre post : List String) (w : String),
        refuseInner m root base w.toList ≠ none →
        refuse false m root base (pre ++ w :: post) ≠ none) ∧
    refuse false onMachine (some proj) proj
      ["python3", "-c", "print(open('/etc/hostname').read())"] = some .absolute ∧
    check [("python3 - <<'EOF'", ["python3", "-", "<<", "EOF"]),
        ("python3 - <<'EOF'\n", ["python3", "-", "<<", "EOF", "\n"])]
      "python3 - <<'EOF'\nprint(open('/etc/hostname').read())\nEOF" = some .absolute ∧
    refuse false onMachine (some proj) proj ["python3", "-c", "import os; os.chdir('~')"] =
      some .home ∧
    refuse false onMachine (some proj) proj ["python3", "-c", "print(10 / 2)"] = none ∧
    refuse false onMachine (some proj) proj ["python3", "-c", "x = 5 & ~3"] = none ∧
    refuse false onMachine (some proj) proj ["awk", "$1 ~ /x/", "f"] = none ∧
    refuse false onMachine (some proj) proj ["curl", "https://example.com/a"] = none ∧
    refuse false onMachine (some proj) proj ["curl", "file:///etc/hostname"] = some .absolute := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro m root base pre post w hi
  apply refuse_some m root base pre post w
  simp only [here]
  revert hi
  cases firstRefusal (refuseWord m root base) (candidates w) <;> simp

/-- DR-084 (amended, GHSA-29vr-ww96-qrqg): "A here-document is found by following the shell's
quotes, comments and here-strings (`<<<`), and a delimiter the check does not take apart exactly as
every shell would (one with a backslash, `$` or a backtick) sets nothing aside; a body is read as
commands when a shell in the same command can run it (`sh <<EOF`, `cat <<EOF | sh`), and not at
all when `cat` or `tee` only writes it to a file." With the advisory's marker in quotes, `<<<`, a
comment, a delimiter in quotes with a trailing space, a backslash-newline before a comment, a
delimiter with a backslash, and bodies fed to `sh`, piped from `cat`, or written by `cat`. -/
@[dr_claim "DR-084.c912"]
theorem heredocs_found_by_following_quotes :
    scanHeredocs "echo '<<X'\ncat /etc/hostname\nX".toList =
      ("echo '<<X'\ncat /etc/hostname\nX".toList, []) ∧
    scanHeredocs "cat <<<X\ncat /etc/hostname\nX".toList =
      ("cat <<<X\ncat /etc/hostname\nX".toList, []) ∧
    scanHeredocs "echo hi # <<X\ncat /etc/hostname\nX".toList =
      ("echo hi # <<X\ncat /etc/hostname\nX".toList, []) ∧
    scanHeredocs "cat <<X'Y'\nXY\ncat /etc/hostname\nX".toList =
      ("cat <<X'Y'\ncat /etc/hostname\nX".toList, [(4, [])]) ∧
    check [("sh <<'EOF'", ["sh", "<<", "EOF"]), ("sh <<'EOF'\n", ["sh", "<<", "EOF", "\n"]),
        ("cat /etc/hostname", ["cat", "/etc/hostname"])]
      "sh <<'EOF'\ncat /etc/hostname\nEOF" = some .absolute ∧
    check [("cat <<'EOF' ", ["cat", "<<", "EOF"]),
        ("cat <<'EOF' | sh\n", ["cat", "<<", "EOF", "|", "sh", "\n"]),
        ("cd\ncat .bashrc", ["cd", "\n", "cat", ".bashrc"])]
      "cat <<'EOF' | sh\ncd\ncat .bashrc\nEOF" = some .cd ∧
    check [("cat > a.py <<'EOF'", ["cat", ">", "a.py", "<<", "EOF"]),
        ("cat > a.py <<'EOF'\n", ["cat", ">", "a.py", "<<", "EOF", "\n"])]
      "cat > a.py <<'EOF'\n#!/usr/bin/env python3\nprint(1)\nEOF" = none ∧
    scanHeredocs "cat <<'EOF '\nx\nEOF \ncat /etc/hostname".toList =
      ("cat <<'EOF '\ncat /etc/hostname".toList, [(4, "x".toList)]) ∧
    scanHeredocs "echo a \\\n# <<X\ncd ~\npwd\nX".toList =
      ("echo a \\\n# <<X\ncd ~\npwd\nX".toList, []) ∧
    scanHeredocs "cat <<EO\\\nF\nx\nEOF\ncat /etc/hostname".toList =
      ("cat <<EO\\\nF\nx\nEOF\ncat /etc/hostname".toList, []) ∧
    check [("cat <<'EOF' ", ["cat", "<<", "EOF"]),
        ("cat <<'EOF' | xargs cat\n", ["cat", "<<", "EOF", "|", "xargs", "cat", "\n"])]
      "cat <<'EOF' | xargs cat\n/etc/hostname\nEOF" = some .absolute ∧
    check [("cat > x.sh <<'EOF'", ["cat", ">", "x.sh", "<<", "EOF"]),
        ("cat > x.sh <<'EOF'\n. ./x.sh", ["cat", ">", "x.sh", "<<", "EOF", "\n", ".", "./x.sh"]),
        ("cat /etc/hostname", ["cat", "/etc/hostname"])]
      "cat > x.sh <<'EOF'\ncat /etc/hostname\nEOF\n. ./x.sh" = some .absolute := by
  and_intros <;> decide +kernel

/-- DR-084 (amended, GHSA-29vr-ww96-qrqg): "A shell's `-c` script and what `eval` runs are read
as commands, and so is any word that holds a command when a shell is in the command (`echo 'cd ~'
| sh`); a newline ends a command as `;` does; `cd` is judged by the word after its options and
refused when that word starts with `~`; and a glob part that can match `..` (`.?`, `.*`, `.[.]`)
counts as `..` when the shell expands it (unquoted)." A quoted glob (`find -name '.*'`) reaches
the words with its glob characters made literal (`_mask_quoted_globs`; `.\uE000` here). -/
@[dr_claim "DR-084.c913"]
theorem scripts_cd_and_globs :
    check [("bash -c 'cd; cat .bashrc'", ["bash", "-c", "cd; cat .bashrc"]),
        ("cd; cat .bashrc", ["cd", ";", "cat", ".bashrc"])]
      "bash -c 'cd; cat .bashrc'" = some .cd ∧
    check [("eval 'cat /etc/hostname'", ["eval", "cat /etc/hostname"]),
        ("cat /etc/hostname", ["cat", "/etc/hostname"])]
      "eval 'cat /etc/hostname'" = some .absolute ∧
    refuse false onMachine (some proj) proj ["cd", "\n", "cat", ".bashrc"] = some .cd ∧
    refuse false onMachine (some proj) proj ["cd", "-P", "&&", "cat", ".bashrc"] = some .cd ∧
    refuse false onMachine (some proj) proj ["cd", "~/", "&&", "cat", ".bashrc"] = some .home ∧
    refuse false onMachine (some proj) proj ["cd", "-P", "sub"] = none ∧
    refuse false onMachine (some proj) proj ["cat", ".?/.?/.?/etc/hostname"] = some .parent ∧
    refuse false onMachine (some proj) proj ["cat", ".*/x"] = some .parent ∧
    refuse false onMachine (some proj) proj ["cat", ".[.]/x"] = some .parent ∧
    refuse false onMachine (some proj) proj ["cat", "{../x,y}"] = some .parent ∧
    refuse false onMachine (some proj) proj ["cat", "*/x", "?.txt", "{a,b}.txt"] = none ∧
    check [("echo 'cd ~; pwd' | sh", ["echo", "cd ~; pwd", "|", "sh"]),
        ("cd ~; pwd", ["cd", "~", ";", "pwd"])]
      "echo 'cd ~; pwd' | sh" = some .home ∧
    refuse false onMachine (some proj) proj ["cd", ".?"] = some .parent ∧
    refuse false onMachine (some proj) proj ["ls", ".*"] = some .parent ∧
    refuse false onMachine (some proj) proj ["find", ".", "-name", ".\uE000", "-prune"] = none := by
  and_intros <;> decide +kernel

/-- DR-084 (Consequences, amended for GHSA-29vr-ww96-qrqg): "it still refuses paths outside the
workspace, but like before, a subshell or an expanded variable reaches the shell unexamined, and
so do a file a command writes and a program other than a shell then reads or runs, and a place a
program works out for itself". What is proved: every word that is not the target of a `cd` starting a command is
checked by its candidates and by the pieces inside it (`refuse_some`; c911 for pieces), and the
five commands of GHSA-29vr-ww96-qrqg, run from the workspace `/home/me/proj` with the words
`shlex` gives them, are refused: a quoted read, `cd ~/`, a here-document fed to `sh`, a
here-document marker inside quotes, and a glob that matches `..`. The here-document reader, `-c`
scripts and `cd` are c912 and c913. Not modelled: `shlex` itself (an oracle) and the shells. -/
@[dr_claim "DR-084.c7"]
theorem outside_paths_refused :
    (∀ (m : List Char → Bool) (root : Option (List (List Char))) (base : List (List Char))
        (pre post : List String) (w : String),
        here m root base w ≠ none →
        refuse false m root base (pre ++ w :: post) ≠ none) ∧
    check [("python3 -c \"print(open('/etc/hostname').read())\"",
        ["python3", "-c", "print(open('/etc/hostname').read())"])]
      "python3 -c \"print(open('/etc/hostname').read())\"" = some .absolute ∧
    check [("cd ~/ && cat .bashrc", ["cd", "~/", "&&", "cat", ".bashrc"])]
      "cd ~/ && cat .bashrc" = some .home ∧
    check [("sh <<'EOF'", ["sh", "<<", "EOF"]), ("sh <<'EOF'\n", ["sh", "<<", "EOF", "\n"]),
        ("cat /etc/hostname", ["cat", "/etc/hostname"])]
      "sh <<'EOF'\ncat /etc/hostname\nEOF" = some .absolute ∧
    check [("echo '<<X'\ncat /etc/hostname\nX",
        ["echo", "<<X", "\n", "cat", "/etc/hostname", "\n", "X"])]
      "echo '<<X'\ncat /etc/hostname\nX" = some .absolute ∧
    check [("cat .?/.?/.?/.?/.?/.?/.?/.?/etc/hostname",
        ["cat", ".?/.?/.?/.?/.?/.?/.?/.?/etc/hostname"])]
      "cat .?/.?/.?/.?/.?/.?/.?/.?/etc/hostname" = some .parent := by
  refine ⟨fun m root base pre post w hw => refuse_some m root base pre post w hw,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end AutoSE.SmallModels.Escapes
