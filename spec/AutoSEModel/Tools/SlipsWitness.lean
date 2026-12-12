/-
DR-085 witnesses withheld from the public branch (security-relevant): Plan's and Design's write
refusal, and the path check reading less than it did before.
-/
import AutoSEModel.Tools.Slips

namespace AutoSE.Tools.SlipsWitness
open AutoSE.Tools.Slips

/-- DR-085.13 lists `perl -i` and git subcommands that change files among the forms Plan and
Design refuse. `perl -pi`, `sed --in-place`, `git -C . add`, and any command after a newline
(the shell runs it; `_words` reads the newline as a space, so the command is not at a command
start) are not refused, and each writes. -/
@[dr_refutes "DR-085.c29" "GHSA-x638-jpj2-3m7x"]
theorem plan_writes_through_the_shell :
    changesFiles ["perl", "-pi", "-e", "s/1/2/", "agent.py"] = none ∧
    changesFiles ["sed", "--in-place", "s/3/4/", "agent.py"] = none ∧
    changesFiles ["git", "-C", ".", "add", "agent.py"] = none ∧
    changesFiles ["ls", "rm", "agent.py"] = none := by decide +kernel

/-- The old check (`54c8e04`, `_ABSOLUTE_PATH = (^|[\s'"=])/`): a `/` at the start or after a
space, quote or `=` anywhere in the command text. -/
def oldAbsAfter (prev : Option Char) : List Char → Bool
  | [] => false
  | c :: rest =>
    (c == '/' && (prev.isNone || prev.any ([' ', '\'', '"', '='].contains ·))) ||
      oldAbsAfter (some c) rest

def oldAbsolute (s : List Char) : Bool := oldAbsAfter none s

/-- The new check examines a word for an outside path only when it starts with `/` or `~`, or
has a `..` part (`_refuse_word`); a quoted argument is one word. -/
@[py_mirror "logic.common.tools.shell._refuse_word"]
def examined (w : String) : Bool :=
  startsWith w "/" || startsWith w "~" ||
    (w.toList.splitOn '/').any (· == ['.', '.'])

/-- DR-085.17 says every path outside other than the seven devices is refused as before.
`python3 -c "print(open('/etc/hostname').read())"` was refused (a `/` after a quote) and is now
run: its words are `python3`, `-c` and `print(open('/etc/hostname').read())`, and none is
examined. -/
@[dr_refutes "DR-085.c30" "GHSA-29vr-ww96-qrqg"]
theorem quoted_outside_path_runs :
    oldAbsolute "python3 -c \"print(open('/etc/hostname').read())\"".toList = true ∧
    (["python3", "-c", "print(open('/etc/hostname').read())"].all fun w => !examined w) = true := by
  decide +kernel

/-- Not tagged, and fixed by GHSA-r238-5fvh-pr53 (the executor now refuses an argument the schema
does not offer): a model could send `wait` although the schema offers none (the executor reserved
only `workspace` and `processes`), so each patient look could last 600 s and the 15 patient looks
two and a half hours, not "about half an hour". -/
theorem patient_budget_with_wait : waitSeconds (some 600) = 600 ∧ maxPatient * 600 = 9000 := by
  decide

end AutoSE.Tools.SlipsWitness
