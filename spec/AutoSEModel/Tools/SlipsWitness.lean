/-
DR-085 witnesses withheld from the public branch (security-relevant): Plan's and Design's write
refusal, and the path check reading less than it did before.
-/
import AutoSEModel.Tools.Slips
import AutoSEModel.SmallModels.Claims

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

/-- The check before GHSA-29vr-ww96-qrqg examined a word for an outside path only when it started
with `/` or `~`, or had a `..` part (`_refuse_word`); a quoted argument was one word. -/
def examined (w : String) : Bool :=
  startsWith w "/" || startsWith w "~" ||
    (w.toList.splitOn '/').any (· == ['.', '.'])

/-- Before GHSA-29vr-ww96-qrqg, kept as the record of the finding. DR-085.17 says every path
outside other than the seven devices is refused as before.
`python3 -c "print(open('/etc/hostname').read())"` was refused (a `/` after a quote) and was then
run: its words are `python3`, `-c` and `print(open('/etc/hostname').read())`, and none was
examined. -/
theorem quoted_outside_path_runs_before :
    oldAbsolute "python3 -c \"print(open('/etc/hostname').read())\"".toList = true ∧
    (["python3", "-c", "print(open('/etc/hostname').read())"].all fun w => !examined w) = true := by
  decide +kernel

/-- DR-085.17: "every other path outside is refused as before." The quoted read the check before
DR-084 refused is refused again: the piece `/etc/hostname` inside the word is checked as a word
(`AutoSE.SmallModels.Escapes.inner_pieces_checked` for every such piece). -/
@[dr_claim "DR-085.c30"]
theorem quoted_outside_path_refused :
    oldAbsolute "python3 -c \"print(open('/etc/hostname').read())\"".toList = true ∧
    SmallModels.Shell.refuse false SmallModels.onMachine (some SmallModels.proj) SmallModels.proj
      ["python3", "-c", "print(open('/etc/hostname').read())"] = some .absolute := by
  decide +kernel

/-- Not tagged: a model may send `wait` although the schema offers none (the executor reserves
only `workspace` and `processes`), so each patient look can last 600 s and the 15 patient looks
two and a half hours, not "about half an hour". -/
theorem patient_budget_with_wait : waitSeconds (some 600) = 600 ∧ maxPatient * 600 = 9000 := by
  decide

end AutoSE.Tools.SlipsWitness
