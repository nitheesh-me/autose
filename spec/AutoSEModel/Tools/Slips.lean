/-
DR-085: long commands, and the small-model slips found on the hackathon tasks
(`src/logic/common/tools/background.py`, `shell.py`, `editing.py`, `filesystem.py`,
`syntax.py`, `invisible.py`, `src/logic/common/agent.py`, `src/logic/requirements.py`,
`src/logic/workflows/staged.py`, `stages.py`, `prompts.py`).

Each decision is mirrored at the level its code decides on: seconds and line counts as `Nat`,
shell words as the list `_words()` returns, prompts as lower-case words, characters as code
points with their Unicode category given by a table, a workspace as the paths in it. The
differential tests in `tests/model/test_differential_slips.py` run the Python on the same
inputs.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude
import AutoSEModel.Pipeline.Facts

namespace AutoSE.Tools.Slips

/-! ## Text helpers (kernel-evaluable) -/

def isPrefixL : List Char → List Char → Bool
  | [], _ => true
  | _, [] => false
  | a :: as, b :: bs => a == b && isPrefixL as bs

/-- `needle in hay` for strings. -/
def hasL (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | h@(_ :: rest) => isPrefixL needle h || hasL needle rest

def has (hay needle : String) : Bool := hasL needle.toList hay.toList

def startsWith (s p : String) : Bool := isPrefixL p.toList s.toList

/-! ## DR-085.1: looking at a background process waits for news -/

def waitDefault : Nat := 120
def waitMax : Nat := 600

/-- `_wait_seconds`: the model's `wait` in whole seconds (`none` when it sends none), clamped
to `[0, 600]`. The tool's schema has no `wait`, so a model that follows it always gets 120. -/
@[py_mirror "logic.common.tools.background._wait_seconds"]
def waitSeconds : Option Int → Nat
  | none => waitDefault
  | some w => if w ≤ 0 then 0 else min w.toNat waitMax

/-- What `process_output` reads of a process: is it running, how many lines it has printed
(`line_count`), and how many the model had been handed (`shown_lines`). -/
structure Proc where
  running : Bool
  lines : Nat
  shown : Nat
  deriving DecidableEq, Repr

/-- `_wait_for_news`: a look waits only while the process runs with nothing unseen. -/
@[py_mirror "logic.common.tools.background._wait_for_news"]
def waits (p : Proc) : Bool := p.running && !(decide (p.lines > p.shown))

/-- `process_output` after its wait (`p` as it is then): the counter it leaves, and whether the
header reports the process as still working. -/
@[py_mirror "logic.common.tools.background.process_output"]
def look (p : Proc) : Proc × Bool :=
  ({ p with shown := p.lines }, p.running && !(decide (p.lines > p.shown)))

/-- `STILL_WORKING` and the rest of the quiet-process header. -/
def stillWorking : String := "it is still working."
def quietNote : String :=
  stillWorking ++ " Some commands print only when they finish: " ++
    "call process_output again to keep waiting. Stopping it throws its work away."

/-! ## DR-085.2: waiting is not a repeat, and not a stall -/

/-- `_check_repeated_call` applies to every shell-side call but `process_output`. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate"]
def repeatChecked (tool : String) : Bool := tool != "process_output"

def maxPatient : Nat := 15
def maxStalled : Nat := 6

/-- The guard's state across rounds of one agent call: digests seen, patient waits used,
stalled rounds. -/
structure Guard where
  seen : List Nat := []
  patient : Nat := 0
  stalled : Nat := 0
  deriving DecidableEq, Repr

/-- One round holding one `process_output` look: its result's digest (after times are
normalised) and whether it reports the process as still working. -/
def round (g : Guard) (digest : Nat) (still : Bool) : Guard :=
  if !g.seen.contains digest then { g with seen := digest :: g.seen, stalled := 0 }
  else if still && decide (g.patient < maxPatient) then
    { g with patient := g.patient + 1, stalled := 0 }
  else { g with stalled := g.stalled + 1 }

/-- The look at which the guard ends the call (1-based), if it does. -/
def endsAt : List (Nat × Bool) → Guard → Nat → Option Nat
  | [], _, _ => none
  | (d, s) :: rest, g, i =>
    let g' := round g d s
    if decide (g'.stalled ≥ maxStalled) then some (i + 1) else endsAt rest g' (i + 1)

/-! ## DR-085.3–4: a timeout says what to do; a command's own `timeout N` -/

/-- `run_command`'s timeout message, given the limit as words. -/
def timedOut (limit : String) : String :=
  "Error: command timed out after " ++ limit ++ " and was stopped. A command that takes " ++
    "longer (a full test suite, an evaluation script) must run in the background: run it " ++
    "again with background=true, then wait for its result with process_output."

/-- The end of `run_command`'s description. -/
def runCommandDescriptionEnd : String :=
  "process_output and end it with stop_process. Run anything slow this way."

def maxTimeout : Nat := 600

/-- `run_command`'s limit: the configured one (`none` = unlimited), raised to a little past the
command's own `timeout N` (`own_timeout`), but never past 600 s. -/
@[py_mirror "logic.common.tools.shell.run_command" "logic.common.tools.shell.own_timeout"]
def effectiveLimit (limit asked : Option Nat) : Option Nat :=
  match limit, asked with
  | some l, some a => if a > l then some (min (a + 5) maxTimeout) else some l
  | l, _ => l

/-! ## DR-085.5: Execute's work is kept when its report has no ledger -/

/-- `track_changes`' `notifying` before #77: a write tool's result that is not an error recorded
its path in `memory.files_changed`, whatever the file held afterwards. -/
def recordedBefore (result : String) : Bool := !startsWith result "Error:"

/-- What `_file_digest` meets at a path: nothing there, a regular file holding `x` (of any
size), or something it cannot tell (no workspace, a path outside it, a directory, a failed
read). `big` says the file is past the 2 MiB snapshot cap. -/
inductive DigestIn where
  | missing
  | file (x : String) (big : Bool := false)
  | unknown
  deriving DecidableEq, Repr

/-- `_file_digest` since #162: the journal's `file_fingerprint`, for a file of any size. The
fingerprint is modelled by the content it is taken of. -/
@[py_mirror "logic.common.changes._file_digest"]
def fileDigest : DigestIn → Option String
  | .missing => some "absent"
  | .file x _ => some ("print:" ++ x)
  | .unknown => none

/-- `_file_digest` before #162, untagged: nothing past the snapshot cap. -/
def fileDigestBefore : DigestIn → Option String
  | .missing => some "absent"
  | .file x big => if big then none else some ("sha256:" ++ x)
  | .unknown => none

/-- `track_changes`' `notifying`: a write tool's result that is not an error records its path
in `memory.files_changed` when the file's digest after the call differs from the one before it
(`_file_digest`), or when the one before could not be read (`none`), where equality proves
nothing (#77). -/
@[py_mirror "logic.common.changes.track_changes"]
def recorded (result : String) (before after : Option String) : Bool :=
  !startsWith result "Error:" && (before.isNone || before != after)

/-- `_keep_ledger`: the statuses kept (all `In Progress`), or `none` to run the stage again.
`allowed` is the stage's statuses, `reqs` the run's requirement ids, `changed` the paths
recorded so far. -/
@[py_mirror "logic.workflows.staged.StagedWorkflow._keep_ledger"]
def keepLedger (allowed : List String) (reqs changed : List String) : Option (List String) :=
  if !allowed.contains "In Progress" || reqs.isEmpty || changed.isEmpty then none
  else some (reqs.map fun _ => "In Progress")

/-! ## DR-085.6: a write that leaves Python unparseable says so -/

/-- `python_problem`: warn when the file is `.py` and the text does not parse (an oracle). -/
@[py_mirror "logic.common.tools.syntax.python_problem"]
def warns (suffix : String) (parses : Bool) : Bool := suffix == ".py" && !parses

/-- What `compile` does with the text: it parses, it raises `SyntaxError` (with the line it
names, `0` when `lineno` is `None`), or it gives up on the text (`ValueError`, as the
`UnicodeEncodeError` of a lone surrogate, which a tool argument can carry from JSON;
`MemoryError` when the parser's stack overflows; `RecursionError` when the compiler's does).
An oracle input: the model does not parse Python. -/
inductive Compiled where
  | parses
  | syntaxError (line : Nat)
  | gaveUp
  deriving DecidableEq, Repr

/-- `python_problem`, path by path: no warning (`none`) for a file that is not `.py`, for text
that parses, and for text `compile` gives up on; otherwise the line the warning names (`0`:
the warning names no line). -/
@[py_mirror "logic.common.tools.syntax.python_problem"]
def problem (suffix : String) : Compiled → Option Nat
  | .syntaxError line => if suffix == ".py" then some line else none
  | _ => none

/-- `warns` is `problem` with the line forgotten, on texts that parse or raise `SyntaxError`
(whatever the line). It is not faithful on a text `compile` gives up on: there `warns ".py"
false` warns and `python_problem` does not, which only `problem` models. -/
theorem warns_is_problem (suffix : String) (parses : Bool) (line : Nat) :
    warns suffix parses =
      (problem suffix (if parses then .parses else .syntaxError line)).isSome := by
  cases parses <;> simp [warns, problem] <;> split <;> simp_all

/-- `write_file`: is the written text checked? An append is not, whether or not the file
exists (#72); `present` is kept for the test's inputs. -/
@[py_mirror "logic.common.tools.filesystem.write_file"]
def writeChecked (append _present : Bool) : Bool := !append

/-- `write_file` before #72: the append branch was taken only when the file already existed,
so an append to a new file was written, and checked, as a whole file. -/
def writeCheckedBefore (append present : Bool) : Bool := !(append && present)

/-! ## DR-085.7 and 16: `edits` sent as JSON text -/

/-- What `raw_decode` makes of the text's longest JSON prefix. -/
inductive Json1 where
  | arr | obj | other | invalid
  deriving DecidableEq, Repr

def strayChars : List Char := [' ', '\n', '\t', ']', '}']

/-- `_decoded`: does text that starts with `[` or `{` become a list of edits? `prefix` is what
the leading JSON value is, `tail` what follows it. -/
@[py_mirror "logic.common.tools.editing._decoded"]
def decodes (prefix_ : Json1) (tail : List Char) : Bool :=
  (prefix_ == .arr || prefix_ == .obj) && tail.all (strayChars.contains ·)

/-- Not whitespace: what is left of `tail` once the text is stripped. -/
def nonSpace (c : Char) : Bool := !(c == ' ' || c == '\n' || c == '\t')

/-- `_undecodable`: does the error say where the text stops parsing? When `raw_decode` fails
on it, at that point; when the leading value is whole and more text follows, where that text
starts (#73). -/
@[py_mirror "logic.common.tools.editing._undecodable"]
def located (prefix_ : Json1) (tail : List Char) : Bool :=
  prefix_ == .invalid || tail.any nonSpace

/-- `_undecodable` before #73: a position only when `raw_decode` failed. -/
def locatedBefore (prefix_ : Json1) : Bool := prefix_ == .invalid

/-! ## DR-085.8: a plan line without its status bracket -/

/-- `parse_requirements`: the status given to a line without a bracket, when the stage allows
exactly one. -/
@[py_mirror "logic.requirements.parse_requirements"]
def bareStatus (allowed : List String) : Option String :=
  match allowed with
  | [s] => some s
  | _ => none

/-! ## DR-085.9: a request that says not to change files -/

/-- The words `_words` splits a prompt into, lower-cased: words, each other character but a
space, and a line break as `"\n"`. -/
def negations : List String := ["don't", "dont", "never", "without"]
def verbStems : List String := ["chang", "modif", "edit", "touch", "alter", "writ"]
def makeVerbs : List String := ["make", "makes", "making", "do", "doing"]
def determiners : List String := ["any", "the", "my", "a"]
def objects : List String :=
  ["file", "files", "code", "anything", "repo", "repository", "codebase", "project"]
def changeNouns : List String :=
  ["change", "changes", "edit", "edits", "modification", "modifications"]
def goesOn : List String :=
  ["and", "or", "so", "then", "just", "only", "please", "thanks", "thank", "at", "whatsoever",
   "yet", "now", "either", "i", "we", "you", "until", "till", "unless", "before", "again",
   "whatever", "here", "right", "this", "as", "because", "since", "while", "i'm", "i'd", "i'll",
   "we're", "we'd", "we'll"]
/-- `_THEN_END`: words that end a request only when the clause ends right after them. -/
def thenEnd : List String := ["directly", "yourself", "today"]
def made : List String := ["made", "needed", "required", "necessary", "wanted"]
def modals : List String := ["should", "must", "will", "shall", "can", "may", "to"]
/-- `_NOT_ENDS`: characters that join a path or a quote to the phrase, not end it. -/
def notEnds : List String := ["/", "'"]
def narrowers : List String :=
  ["in", "under", "inside", "within", "except", "other", "but", "outside"]
def leadsIn : List String :=
  ["make", "please", "want", "like", "but", "and", "just", "so", "sure", "ensure", "absolutely",
   "strictly"]

/-- `c.isalnum() or c == "_"`: Unicode. -/
def isWordChar (c : Char) : Bool := Py.Str.isalnumChar c || c == '_'

@[py_mirror "logic.workflows.staged._is_change_verb"]
def isVerb (w : String) : Bool :=
  verbStems.any fun s => startsWith w s && (w.toList.drop s.length).all isWordChar

/-- `_skip`: past a line break inside a phrase. (`_words` keeps at most one in a row; this
drops any number, which is the same on its output.) -/
@[py_mirror "logic.workflows.staged._skip"]
def dropBreaks : List String → List String
  | w :: rest => if w = "\n" then dropBreaks rest else w :: rest
  | [] => []

/-- Where a negation ends: after `do not`, or after one of `negations`. -/
def afterNegation : List String → Option (List String)
  | w :: rest =>
    if w = "do" then
      match dropBreaks rest with
      | "not" :: r => some (dropBreaks r)
      | _ => none
    else if negations.contains w then some (dropBreaks rest) else none
  | [] => none

/-- `_is_word`: the token starts with a letter, a digit or `_` (ASCII here; the Python takes
any Unicode letter or digit). -/
@[py_mirror "logic.workflows.staged._is_word"]
def isWordToken (w : String) : Bool :=
  match w.toList with
  | c :: _ => isWordChar c
  | [] => false

/-- `_is_mark`: a token that is not a word, other than `/` and `'`. -/
@[py_mirror "logic.workflows.staged._is_mark"]
def isMark (w : String) : Bool := !(isWordToken w) && !(notEnds.contains w)

/-- `_ends`: the clause ends here, or the next word starts another one. A line break ends it
unless the next line goes on with one of `narrowers`. -/
@[py_mirror "logic.workflows.staged._plain_ends"]
def plainEnds : List String → Bool
  | [] => true
  | w :: rest =>
    if w = "\n" then
      match dropBreaks rest with
      | x :: _ => !(narrowers.contains x)
      | [] => true
    else isMark w || goesOn.contains w ||
      (w == "for" && rest.head? == some "now")

@[py_mirror "logic.workflows.staged._ends"]
def ends : List String → Bool
  | [] => true
  | w :: rest => plainEnds (w :: rest) || (thenEnd.contains w && plainEnds rest)

def objectThenEnd : List String → Bool
  | o :: rest => objects.contains o && ends rest
  | [] => false

/-- An optional "source" ("the source code"), then an object ending its clause. -/
def sourceThenObject : List String → Bool
  | m :: rest => if m = "source" then objectThenEnd (dropBreaks rest) else objectThenEnd (m :: rest)
  | [] => false

/-- `_object_ends`: `[any|the|my|a] [source] object`, ending its clause. -/
@[py_mirror "logic.workflows.staged._object_ends"]
def objectEnds (ws : List String) : Bool :=
  match dropBreaks ws with
  | d :: rest =>
    if determiners.contains d then sourceThenObject (dropBreaks rest)
    else sourceThenObject (d :: rest)
  | [] => false

/-- `_after_made`: past "(should|must|…|to) be made", "(are|is) needed" or "made", if there. -/
@[py_mirror "logic.workflows.staged._after_made"]
def afterMade : List String → Option (List String)
  | a :: b :: c :: rest =>
    if modals.contains a && b == "be" && made.contains c then some rest
    else if (a == "are" || a == "is") && made.contains b then some (c :: rest)
    else if made.contains a then some (b :: c :: rest) else none
  | [a, b] =>
    if (a == "are" || a == "is") && made.contains b then some []
    else if made.contains a then some [b] else none
  | [a] => if made.contains a then some [] else none
  | [] => none

/-- `_changes_end`: after "changes" and any "should be made" or "needed", the clause ends, or
goes on "to the code" and ends. -/
@[py_mirror "logic.workflows.staged._changes_end"]
def changesEnd (ws : List String) : Bool :=
  let ws := (afterMade (dropBreaks ws)).getD ws
  match dropBreaks ws with
  | "to" :: rest => objectEnds rest || ends ws
  | _ => ends ws

def nounOnlyThenEnd : List String → Bool
  | n :: rest => changeNouns.contains n && changesEnd rest
  | [] => false

/-- `_KINDS`: "file changes", "code changes". -/
def kinds : List String := ["file", "code"]

/-- An optional kind, then a change noun, then the end. -/
def nounThenEnd : List String → Bool
  | m :: rest => if kinds.contains m then nounOnlyThenEnd (dropBreaks rest)
    else nounOnlyThenEnd (m :: rest)
  | [] => false

def changesThenEnd (ws : List String) : Bool :=
  match dropBreaks ws with
  | d :: rest =>
    if determiners.contains d then nounThenEnd (dropBreaks rest) else nounThenEnd (d :: rest)
  | [] => false

/-- A negated request: "do not change any files", "do not make any changes". -/
def negatedAt (ws : List String) : Bool :=
  match afterNegation ws with
  | some (v :: rest) =>
    (isVerb v && objectEnds rest) || (makeVerbs.contains v && changesThenEnd rest)
  | _ => false

/-- Whether "no changes" can start a request after `prev` (`none`: the start of the text). -/
def leadIn : Option String → Bool
  | none => true
  | some p => isMark p || leadsIn.contains p

def noChangesAt (prev : Option String) : List String → Bool
  | w :: rest =>
    w == "no" && leadIn prev &&
      (match dropBreaks rest with
       | "changes" :: r => changesEnd r
       | k :: more =>
         kinds.contains k &&
           (match dropBreaks more with
            | "changes" :: r => changesEnd r
            | _ => false)
       | _ => false)
  | [] => false

/-- `_asks_at`: a whole request for no changes starts at the head of `ws`, after `prev`. -/
@[py_mirror "logic.workflows.staged._asks_at"]
def matchesAt (prev : Option String) (ws : List String) : Bool :=
  negatedAt ws || noChangesAt prev ws

def scan (prev : Option String) : List String → Bool
  | [] => false
  | ws@(w :: rest) => matchesAt prev ws || scan (some w) rest

/-- `asks_for_no_changes` over the prompt's words: a request starts at some word. -/
@[py_mirror "logic.workflows.staged.asks_for_no_changes"]
def asksNoChanges (ws : List String) : Bool := scan none ws

/-- `_NO_CHANGES` before #75 and #76: a negated change verb and its object, unless one of
`narrowers` follows, or "no changes" anywhere. Kept for the witnesses below; not a
mirror. -/
def afterNegationBefore : List String → Option (List String)
  | "do" :: "not" :: rest => some rest
  | w :: rest => if negations.contains w then some rest else none
  | [] => none

def objectThenFreeBefore : List String → Bool
  | o :: rest => objects.contains o && !(rest.head?.any (narrowers.contains ·))
  | [] => false

def matchesAtBefore (ws : List String) : Bool :=
  (match afterNegationBefore ws with
   | some (v :: rest) =>
     isVerb v &&
       ((match rest with
         | d :: more => determiners.contains d && objectThenFreeBefore more
         | [] => false) || objectThenFreeBefore rest)
   | _ => false) ||
  (match ws with
   | "no" :: "changes" :: _ => true
   | "no" :: "file" :: "changes" :: _ => true
   | _ => false)

def asksNoChangesBefore : List String → Bool
  | [] => false
  | ws@(_ :: rest) => matchesAtBefore ws || asksNoChangesBefore rest

/-! ## DR-085.10: characters that do not show -/

/-- `_is_invisible`, with the Unicode category as an input: a space (Zs) other than U+0020,
or a format character (Cf) past ASCII (#71). -/
@[py_mirror "logic.common.tools.invisible._is_invisible"]
def isInvisible (cp : Nat) (cat : String) : Bool :=
  (cat == "Zs" && cp != 0x20) || (cp > 127 && cat == "Cf")

/-- The kinds of invisible character in `text`, each once, in order of first appearance. -/
def invisibleKinds (text : List (Nat × String)) : List Nat :=
  ((text.filter fun (c, k) => isInvisible c k).map (·.1)).eraseDups

/-- `invisible_note`: how many kinds it names (none means no note). `text` is code points
with their Unicode category. Every kind is named (#71). -/
@[py_mirror "logic.common.tools.invisible.invisible_note"]
def named (text : List (Nat × String)) : Nat := (invisibleKinds text).length

/-- `_escape`: `\u` and the code point in lower-case hex, at least four digits. -/
@[py_mirror "logic.common.tools.invisible._escape"]
def escapeU (cp : Nat) : String :=
  let digits := Nat.toDigits 16 cp
  "\\u" ++ String.ofList (List.replicate (4 - digits.length) '0' ++ digits)

/-- What `invisible_note` says, beyond how many kinds it names: `none` when the text holds no
invisible character; otherwise the kinds named, the line of the first one (counted from
`firstLine`), the at most 12 code points before it on its line, and the escape it suggests,
for the most frequent kind (on a tie the one seen first, as `Counter.most_common` keeps
insertion order). -/
@[py_mirror "logic.common.tools.invisible.invisible_note"]
def noteFacts (firstLine : Nat) (text : List (Nat × String)) :
    Option (Nat × Nat × List Nat × String) :=
  match invisibleKinds text with
  | [] => none
  | k :: ks =>
    let count (c : Nat) := (text.filter (·.1 == c)).length
    let best := ks.foldl (fun b c => if count c > count b then c else b) k
    let cps := text.map (·.1)
    let first := (cps.zip (text.map fun (c, cat) => isInvisible c cat)).findIdx (·.2)
    let upto := cps.take first
    let line := firstLine + (upto.filter (· == 10)).length
    let lineStart := upto.length - ((upto.reverse.findIdx? (· == 10)).getD upto.length)
    let before := upto.drop (max lineStart (first - 12))
    some ((k :: ks).length, line, before, escapeU best)

/-- `_LOOKALIKE_SPACES` before #71. -/
def lookalikeSpacesBefore : List Nat := [0xA0, 0x2007, 0x202F, 0x3000]

/-- `_is_invisible` before #71: four spaces by name, and category Cf (the flag). -/
def isInvisibleBefore (cp : Nat) (cf : Bool) : Bool :=
  lookalikeSpacesBefore.contains cp || (cp > 127 && cf)

/-- `invisible_note` before #71: at most three kinds named. -/
def namedBefore (text : List (Nat × Bool)) : Nat :=
  min ((text.filter fun (c, f) => isInvisibleBefore c f).map (·.1)).eraseDups.length 3

/-! ## DR-085.11: a tool typed as a shell command -/

/-- `TOOL_NAMES_NOT_COMMANDS`. -/
def toolNames : List String :=
  ["read_file", "list_files", "search_files", "find_files", "write_file", "edit_file",
   "git_status", "git_diff", "git_log", "process_output", "stop_process", "web_search",
   "fetch_url"]

/-- `_tool_typed_as_command`, applied when the command exits 127: the first word, when it is
a tool's name. -/
@[py_mirror "logic.common.tools.shell._tool_typed_as_command"]
def toolTyped (words : List String) (code : Nat) : Option String :=
  if code != 127 then none
  else match words with
    | w :: _ => if toolNames.contains w then some w else none
    | [] => none

def toolNote (t : String) : String :=
  t ++ " is one of your tools, not a shell command: call the " ++ t ++ " tool itself."

/-! ## DR-085.12: a misremembered workspace path -/

/-- Where `run_command` runs, for an absolute `cwd` (components from `/`) given a workspace
root: `some (inRoot, says)` when it runs, `none` when refused. `inside` is whether the cwd
resolves inside the workspace. -/
inductive Where where
  | given | root (said : Bool) | refused
  deriving DecidableEq, Repr

@[py_mirror "logic.common.tools.shell._misremembered_root"]
def misremembered (cwd root : List String) : Bool := cwd.getLast? == root.getLast? && cwd != root

/-- `run_command`: a misremembered root runs at the root and says so, in the foreground and
in the background (#74). -/
@[py_mirror "logic.common.tools.shell.run_command"]
def runsIn (inside _background : Bool) (cwd root : List String) : Where :=
  if inside then .given
  else if misremembered cwd root then .root true
  else .refused

/-- `run_command` before #74: the background branch returned before the note was added. -/
def runsInBefore (inside background : Bool) (cwd root : List String) : Where :=
  if inside then .given
  else if misremembered cwd root then .root (!background)
  else .refused

/-! ## DR-085.13: Plan and Design cannot write through the shell -/

def writingPrograms : List String :=
  ["cp", "mv", "rm", "rmdir", "mkdir", "touch", "tee", "patch", "truncate", "ln", "dd"]
def writingGit : List String :=
  ["add", "am", "apply", "checkout", "cherry-pick", "clean", "commit", "merge", "mv", "pull",
   "rebase", "reset", "restore", "revert", "rm", "stash", "switch"]
def commandBreaks : List String := [";", "&", "&&", "|", "||", "(", ")", "\n"]
def redirects : List String := [">", ">>", ">|", "&>", "&>>"]

/-- `Path(word).name`: the last non-empty `/`-separated part. -/
def baseName (w : String) : String :=
  ((w.toList.splitOn '/').filter (· ≠ [])).getLast?.map String.ofList |>.getD ""

def isNameStart (c : Char) : Bool := c.isAlpha || c == '_'
def isNameChar (c : Char) : Bool := isWordChar c || c == '.' || c == '-'

/-- `_ASSIGNMENT.match`: up to two dashes, a name, `=`. -/
def isAssignment (w : String) : Bool :=
  let l := w.toList
  let body := if l.take 2 == ['-', '-'] then l.drop 2 else if l.take 1 == ['-'] then l.drop 1 else l
  match body with
  | c :: rest => isNameStart c && (match rest.span isNameChar with
      | (_, '=' :: _) => true
      | _ => false)
  | [] => false

def redirectFound : List String → Option String
  | w :: rest =>
    if redirects.contains w then
      let target := rest.head?.getD ""
      if target != "/dev/null" && target != "" && !startsWith target "&" then
        some (w ++ " " ++ target)
      else redirectFound rest
    else redirectFound rest
  | [] => none

def gitSub (rest : List String) : String := (rest.find? (!startsWith · "-")).getD ""

def programFound : Bool → List String → Option String
  | _, [] => none
  | start, w :: rest =>
    if commandBreaks.contains w then programFound true rest
    else if !start || isAssignment w then programFound start rest
    else
      let name := baseName w
      let next := rest.take 3
      if writingPrograms.contains name then some name
      else if (name == "sed" || name == "perl") && next.any (startsWith · "-i") then
        some (name ++ " -i")
      else if name == "git" && writingGit.contains (gitSub next) then
        some ("git " ++ gitSub next)
      else programFound false rest

/-- `changes_files` over the command's shell words (`_words`): the part that writes, or none. -/
@[py_mirror "logic.common.tools.shell.changes_files"]
def changesFiles (words : List String) : Option String :=
  (redirectFound words).orElse fun _ => programFound true words

/-- `_reading_shell`'s refusal. -/
def readingRefusal (stage found : String) : String :=
  "Refused: " ++ stage ++ " does not change files (" ++ found ++ "). " ++
    (if stage == "Design" then
      "Your design note is your reply: write it there and the next stage gets it."
    else "Read and decide here; put the change in the plan and the next stage will make it.")

/-! ## DR-085.17: `/dev/null` is not outside the workspace -/

/-- `_HARMLESS_DEVICES`. -/
def harmlessDevices : List String :=
  ["/dev/null", "/dev/stdin", "/dev/stdout", "/dev/stderr", "/dev/zero", "/dev/random",
   "/dev/urandom"]

/-! ## DR-085.18: a path that is not there names what probably was meant -/

/-- `Path(name).with_suffix(".py")`: an existing suffix (a dot after the first character, not
at the end) is replaced, otherwise `.py` is added. -/
def withPy (name : String) : String :=
  let l := name.toList
  let dots := (List.range l.length).filter fun i => l[i]? == some '.'
  match dots.getLast? with
  | some i => if i > 0 && i + 1 < l.length then String.ofList (l.take i) ++ ".py" else name ++ ".py"
  | none => name ++ ".py"

/-- `not_found`'s suggestions for a relative `given` path (its parts), in a workspace whose
files and folders are `files` and `dirs` (paths as parts): first each leading part that is a
module (`with_suffix(".py")` of the leading parts), then, walking folders in `os.walk` order (sorted
pre-order, which is the lexicographic order of their parts), each place a file or folder named
like the last part is found, until three are found. The 2,000-folder cap is not modelled. -/
@[py_mirror "logic.common.tools.filesystem.not_found"]
def suggestions (files dirs walk : List (List String)) (given : List String) : List (List String) :=
  let mods := ((List.range given.length).drop 1).filterMap fun i =>
    let pre := given.take i
    let m := pre.dropLast ++ [withPy (pre.getLast?.getD "")]
    if files.contains m then some m else none
  let last := given.getLast?.getD ""
  let step := fun (near : List (List String)) (d : List String) =>
    if near.length ≥ 3 then near
    else if (files.contains (d ++ [last]) || dirs.contains (d ++ [last])) &&
        d ++ [last] != given && !near.contains (d ++ [last]) then near ++ [d ++ [last]]
    else near
  (walk.foldl step mods).take 3

/-! ## DR-085.14 (withdrawn) and 15: facts read from the source -/

/-- Does any write tool warn that a function is no longer defined? (Read by a test.) -/
def removedFunctionWarning : Bool := false

/-- Does the Design prompt say the reply is the note and not a file? (Read by a test.) -/
def designPromptNotAFile : Bool := true

/-- The stages whose `run_command` refuses writes (`StageSpec.reads_only`). -/
def readsOnlyStages : List String := ["design", "plan"]

/-! ## Claims -/

/-- DR-085.1: a look waits only while the process runs and has printed nothing the model has
not been handed, and with no `wait` argument (the schema offers none) for 120 s. -/
@[dr_claim "DR-085.c1"]
theorem waits_for_news (p : Proc) :
    waits p = (p.running && decide (p.lines ≤ p.shown)) ∧ waitSeconds none = 120 ∧
      ∀ w, waitSeconds w ≤ waitMax := by
  refine ⟨?_, rfl, fun w => ?_⟩
  · unfold waits; cases p.running <;> simp
    by_cases h : p.shown < p.lines <;> simp [h] <;> omega
  · cases w with
    | none => decide
    | some w =>
      simp only [waitSeconds, waitMax]
      split
      · omega
      · exact Nat.min_le_right _ _

/-- DR-085.1: after a look the process remembers the count it was shown up to. -/
@[dr_claim "DR-085.c2"]
theorem remembers_shown (p : Proc) : (look p).1.shown = p.lines := rfl

/-- DR-085.1: a quiet running process is reported as still working, with the advice to call
again and the warning that stopping it throws its work away. -/
@[dr_claim "DR-085.c3"]
theorem quiet_reported (p : Proc) (h : p.running = true) (hq : p.lines ≤ p.shown) :
    (look p).2 = true ∧ has quietNote "call process_output again to keep waiting" ∧
      has quietNote "Stopping it throws its work away" := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  simp [look, h]; omega

/-- DR-085.2: `process_output` is never refused as an identical repeat. -/
@[dr_claim "DR-085.c4"]
theorem waiting_not_a_repeat : repeatChecked "process_output" = false := rfl

/-- DR-085.2: identical looks at a quiet running process: the first is new, the next 15 count
as patient waits, and six stalled looks later the guard ends the call — at look 22. -/
@[dr_claim "DR-085.c5"]
theorem patient_then_stalled :
    endsAt (List.replicate 30 (7, true)) {} 0 = some 22 ∧
      endsAt (List.replicate 30 (7, false)) {} 0 = some 7 := by decide

/-- DR-085.3: the timeout message says to rerun with `background=true` and wait with
`process_output`. -/
@[dr_claim "DR-085.c6"]
theorem timeout_says_what_to_do :
    has (timedOut "120 seconds") "background=true" ∧
      has (timedOut "120 seconds") "process_output" := by decide +kernel

/-- DR-085.3: the tool description tells the model to run anything slow in the background. -/
@[dr_claim "DR-085.c7"]
theorem description_says_background : has runCommandDescriptionEnd "Run anything slow this way." := by
  decide +kernel

/-- DR-085.4: `timeout 300 python run.py` under the 120 s limit runs for 305 s (so `timeout` ends
it itself), a limit never exceeds 600 s through this rule, and an unlimited one stays so. -/
@[dr_claim "DR-085.c8"]
theorem own_timeout_honoured :
    effectiveLimit (some 120) (some 300) = some 305 ∧
    (∀ l a r, l ≤ maxTimeout → effectiveLimit (some l) a = some r → r ≤ maxTimeout) ∧
    (∀ a, effectiveLimit none a = none) := by
  refine ⟨rfl, fun l a r hl h => ?_, fun a => rfl⟩
  cases a with
  | none => simp [effectiveLimit] at h; omega
  | some a =>
    simp only [effectiveLimit] at h
    split at h <;> simp at h <;> omega

def executeStatuses : List String := (Pipeline.Facts.stageStatuses.lookup "execute").getD []
def planStatuses : List String := (Pipeline.Facts.stageStatuses.lookup "plan").getD []

/-- DR-085.5: an Execute whose ledger is lost after it changed a file keeps its requirements, all
`In Progress`, and the stage ends. -/
@[dr_claim "DR-085.c9"]
theorem lost_ledger_kept (reqs changed : List String) (hr : reqs ≠ []) (hc : changed ≠ []) :
    keepLedger executeStatuses reqs changed = some (reqs.map fun _ => "In Progress") := by
  have h1 : "In Progress" ∈ executeStatuses := by decide
  simp [keepLedger, h1, List.isEmpty_iff, hr, hc]

/-- A write as the run saw it: the file before and after, and the tool's result. -/
structure Write where
  path : String
  before : String
  after : String
  result : String
  deriving DecidableEq, Repr

/-- The paths `memory.files_changed` holds after the writes, both snapshots readable. -/
def changedPaths (ws : List Write) : List String :=
  (ws.filter fun w => recorded w.result (some w.before) (some w.after)).map (·.path)

/-- The same before #77, when any write that was not an error counted. -/
def changedPathsBefore (ws : List Write) : List String :=
  (ws.filter (recordedBefore ·.result)).map (·.path)

/-- The witness #77 was filed with. DR-085.5 says the rule applies only when the run changed a
file through the write tools. A `write_file` that writes back what the file already held returns
"Wrote …", which was recorded, so an Execute that changed nothing kept its ledger instead of
running again. -/
theorem unchanged_write_keeps_ledger :
    let w : Write := ⟨"x.py", "a = 1\n", "a = 1\n", "Wrote 1 line(s) to x.py"⟩
    w.before = w.after ∧
      keepLedger executeStatuses ["R1"] (changedPathsBefore [w]) = some ["In Progress"] := by
  decide +kernel

/-- The same input now: the write is not recorded, and the stage is run again. A write that did
change the file still keeps the ledger. -/
example :
    let w : Write := ⟨"x.py", "a = 1\n", "a = 1\n", "Wrote 1 line(s) to x.py"⟩
    let w2 : Write := ⟨"x.py", "a = 1\n", "a = 2\n", "Wrote 1 line(s) to x.py"⟩
    keepLedger executeStatuses ["R1"] (changedPaths [w]) = none ∧
      keepLedger executeStatuses ["R1"] (changedPaths [w, w2]) = some ["In Progress"] := by
  decide +kernel

/-- DR-085.5: the ledger is kept only when some write through the write tools succeeded and
left its file holding something else; an Execute whose writes all left their files as they were
is run again. -/
@[dr_claim "DR-085.c10"]
theorem ledger_kept_only_after_a_change (allowed reqs : List String) (ws : List Write) :
    ((keepLedger allowed reqs (changedPaths ws)).isSome = true →
      ∃ w ∈ ws, w.before ≠ w.after ∧ startsWith w.result "Error:" = false) ∧
    ((∀ w ∈ ws, w.before = w.after) → keepLedger allowed reqs (changedPaths ws) = none) := by
  constructor
  · intro h
    have hne : changedPaths ws ≠ [] := by
      intro he; simp [keepLedger, he] at h
    obtain ⟨p, hp⟩ := List.exists_mem_of_ne_nil _ hne
    simp only [changedPaths, List.mem_map, List.mem_filter] at hp
    obtain ⟨w, ⟨hw, hr⟩, -⟩ := hp
    refine ⟨w, hw, ?_, ?_⟩ <;> simp_all [recorded]
  · intro hall
    have he : changedPaths ws = [] := by
      simp only [changedPaths, List.map_eq_nil_iff, List.filter_eq_nil_iff]
      intro w hw
      simp [recorded, hall w hw]
    simp [keepLedger, he]

/-- DR-085.5: Plan is still retried: its one status is not `In Progress`. -/
@[dr_claim "DR-085.c11"]
theorem plan_retried (reqs changed : List String) : keepLedger planStatuses reqs changed = none := by
  have h : "In Progress" ∉ planStatuses := by decide
  simp [keepLedger, h]

/-- DR-085.6: a whole-file write of Python that does not parse says so; other files and
parseable text get no warning. -/
@[dr_claim "DR-085.c12"]
theorem unparseable_warns :
    warns ".py" false = true ∧ (∀ s, warns s true = false) ∧ warns ".txt" false = false ∧
      writeChecked false true = true ∧ writeChecked false false = true := by
  refine ⟨rfl, fun s => by simp [warns], rfl, rfl, rfl⟩

/-- DR-085.6: an append is not checked, whether or not the file exists yet; a whole-file write
is. -/
@[dr_claim "DR-085.c13"]
theorem appends_unchecked (present : Bool) :
    writeChecked true present = false ∧ writeChecked false present = true := ⟨rfl, rfl⟩

/-- The #72 witness on `write_file` as it was: an append to a file that did not exist yet took
the whole-file branch, so the first part of a file written in parts was checked. Untagged: the
claim is now proved above. -/
theorem first_append_checked : writeCheckedBefore true false = true := rfl

example : writeChecked true false = false := rfl

/-- DR-085.7: a JSON array (or one object) followed only by stray `]`, `}` or whitespace is
decoded. -/
@[dr_claim "DR-085.c14"]
theorem stray_brackets_ignored :
    decodes .arr [']', '}', ' '] = true ∧ decodes .arr [] = true ∧ decodes .obj ['\n'] = true ∧
      decodes .invalid [] = false := by decide

/-- DR-085.16: JSON text in `edits` that starts as an array or object (or breaks before its
first value ends) and is not decoded says where it breaks: where `raw_decode` failed, or where
the text after a whole value starts. -/
@[dr_claim "DR-085.c15"]
theorem undecoded_text_located (p : Json1) (tail : List Char) (hp : p ≠ .other)
    (h : decodes p tail = false) : located p tail = true := by
  cases p with
  | other => exact absurd rfl hp
  | invalid => rfl
  | arr | obj =>
    have h' : tail.all (strayChars.contains ·) = false := by simpa [decodes] using h
    obtain ⟨c, hc, hns⟩ := List.all_eq_false.mp h'
    simp only [located, Bool.or_eq_true, List.any_eq_true]
    refine Or.inr ⟨c, hc, ?_⟩
    simp only [strayChars, List.contains_cons, List.contains_nil, Bool.or_false,
      Bool.or_eq_true, beq_iff_eq, not_or] at hns
    simp [nonSpace, hns.1, hns.2.1, hns.2.2.1]

/-- The #73 witness on `_undecodable` as it was: text whose leading array is whole but is
followed by a word was not decoded, and the error gave no position, since `raw_decode`
succeeded on it. Untagged: the claim is now proved above. -/
theorem trailing_text_unlocated :
    decodes .arr [' ', 'x'] = false ∧ locatedBefore .arr = false := by decide

example : located .arr [' ', 'x'] = true := by decide

/-- DR-085.8: a Plan line without a bracket gets Plan's one status; Execute, with three, gets
none. -/
@[dr_claim "DR-085.c16"]
theorem bare_plan_line : bareStatus planStatuses = some "Not Started" ∧
    bareStatus executeStatuses = none := by decide

/-- DR-085.9: the three phrasings the DR names switch the nudge off; its narrow example does
not. -/
@[dr_claim "DR-085.c17"]
theorem no_change_phrases :
    asksNoChanges ["do", "not", "change", "any", "files"] = true ∧
    asksNoChanges ["don't", "modify", "the", "code"] = true ∧
    asksNoChanges ["no", "changes"] = true ∧
    asksNoChanges ["don't", "edit", "anything", "in", "harness/"] = false := by decide +kernel

/-- The ways the Python spells "do not": `do not`, and each of `negations`. -/
def negPrefixes : List (List String) :=
  [["do", "not"], ["don't"], ["dont"], ["never"], ["without"]]

/-- An optional determiner: none, or one of `determiners`. -/
def detSlots : List (List String) := [[], ["any"], ["the"], ["my"], ["a"]]

/-- An optional kind before a change noun: none, "code" or "file". -/
def kindSlots : List (List String) := [[], ["code"], ["file"]]

/-- A negated "change the code" followed by a word that does not end the clause is not a
request for no changes, whatever the verb (other than "make", whose "any code changes" is a
request) and whatever follows. -/
theorem narrow_object_not_matched (n : List String) (v : String) (d : List String) (o w : String)
    (rest : List String) (hn : n ∈ negPrefixes) (hv : v ≠ "\n")
    (hm : makeVerbs.contains v = false) (hd : d ∈ detSlots) (ho : o ∈ objects)
    (hw : ends (w :: rest) = false) :
    negatedAt (n ++ v :: d ++ o :: w :: rest) = false := by
  have hm' : v ∉ makeVerbs := by simpa using hm
  simp only [negPrefixes, detSlots, objects, List.mem_cons, List.mem_nil_iff, or_false] at hn hd ho
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [negatedAt, afterNegation, negations, dropBreaks, objectEnds, sourceThenObject,
      objectThenEnd,
      changesThenEnd, nounThenEnd, nounOnlyThenEnd, kinds, determiners, objects, changeNouns, hv,
      hm', hw]

/-! A change noun never ends a clause. -/

theorem ends_change (t : List String) : ends ("change" :: t) = false := by
  have h0 : ("change" : String) ≠ "\n" := by decide
  have h1 : isMark "change" = false := by decide +kernel
  have h2 : "change" ∉ goesOn := by decide
  have h3 : "change" ∉ thenEnd := by decide
  simp [ends, plainEnds, h0, h1, h2, h3]

theorem ends_changes (t : List String) : ends ("changes" :: t) = false := by
  have h0 : ("changes" : String) ≠ "\n" := by decide
  have h1 : isMark "changes" = false := by decide +kernel
  have h2 : "changes" ∉ goesOn := by decide
  have h3 : "changes" ∉ thenEnd := by decide
  simp [ends, plainEnds, h0, h1, h2, h3]

theorem ends_edit (t : List String) : ends ("edit" :: t) = false := by
  have h0 : ("edit" : String) ≠ "\n" := by decide
  have h1 : isMark "edit" = false := by decide +kernel
  have h2 : "edit" ∉ goesOn := by decide
  have h3 : "edit" ∉ thenEnd := by decide
  simp [ends, plainEnds, h0, h1, h2, h3]

theorem ends_edits (t : List String) : ends ("edits" :: t) = false := by
  have h0 : ("edits" : String) ≠ "\n" := by decide
  have h1 : isMark "edits" = false := by decide +kernel
  have h2 : "edits" ∉ goesOn := by decide
  have h3 : "edits" ∉ thenEnd := by decide
  simp [ends, plainEnds, h0, h1, h2, h3]

theorem ends_modification (t : List String) : ends ("modification" :: t) = false := by
  have h0 : ("modification" : String) ≠ "\n" := by decide
  have h1 : isMark "modification" = false := by decide +kernel
  have h2 : "modification" ∉ goesOn := by decide
  have h3 : "modification" ∉ thenEnd := by decide
  simp [ends, plainEnds, h0, h1, h2, h3]

theorem ends_modifications (t : List String) : ends ("modifications" :: t) = false := by
  have h0 : ("modifications" : String) ≠ "\n" := by decide
  have h1 : isMark "modifications" = false := by decide +kernel
  have h2 : "modifications" ∉ goesOn := by decide
  have h3 : "modifications" ∉ thenEnd := by decide
  simp [ends, plainEnds, h0, h1, h2, h3]

/-- A negated "make any changes" followed by something other than the end of the clause or
"to the code" and its end ("to harness/") is not a request for no changes. -/
theorem narrow_changes_not_matched (n : List String) (v : String) (d k : List String)
    (c : String) (tail : List String) (hn : n ∈ negPrefixes) (hv : v ≠ "\n") (hd : d ∈ detSlots)
    (hk : k ∈ kindSlots) (hc : c ∈ changeNouns) (ht : changesEnd tail = false) :
    negatedAt (n ++ v :: d ++ k ++ c :: tail) = false := by
  simp only [negPrefixes, detSlots, kindSlots, changeNouns, List.mem_cons, List.mem_nil_iff,
    or_false] at hn hd hk hc
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    rcases hk with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [negatedAt, afterNegation, negations, dropBreaks, objectEnds, sourceThenObject,
      objectThenEnd,
      changesThenEnd, nounThenEnd, nounOnlyThenEnd, kinds, determiners, objects, changeNouns,
      ends_change, ends_changes, ends_edit, ends_edits, ends_modification, ends_modifications,
      hv, ht]

/-- "no changes" after a word that cannot lead into a request ("with no changes", "there are
no changes") is not one. -/
theorem mention_not_matched (p : String) (ws : List String)
    (hp : isMark p = false) (hl : leadsIn.contains p = false) :
    noChangesAt (some p) ws = false := by
  cases ws with
  | nil => rfl
  | cons w rest => simp only [noChangesAt, leadIn, hp, hl, Bool.or_self, Bool.and_false,
      Bool.false_and]

/-- DR-085.9: a narrower request keeps the nudge. A negated phrase that does not end its
clause, and "no changes" where it cannot start a request, are not matched; on the issue's
inputs the whole prompt is not. -/
@[dr_claim "DR-085.c18"]
theorem narrower_request_keeps_nudge :
    (∀ n v d o w rest, n ∈ negPrefixes → v ≠ "\n" → makeVerbs.contains v = false →
      d ∈ detSlots → o ∈ objects →
      ends (w :: rest) = false → negatedAt (n ++ v :: d ++ o :: w :: rest) = false) ∧
    (∀ n v d k c tail, n ∈ negPrefixes → v ≠ "\n" → d ∈ detSlots → k ∈ kindSlots →
      c ∈ changeNouns → changesEnd tail = false →
      negatedAt (n ++ v :: d ++ k ++ c :: tail) = false) ∧
    (∀ p ws, isMark p = false → leadsIn.contains p = false →
      noChangesAt (some p) ws = false) ∧
    asksNoChanges ["fix", "the", "off-by-one", "in", "pager", ".", "py", ".", "don't", "change",
      "the", "code", "style", "."] = false ∧
    asksNoChanges ["fix", "the", "crash", "when", "saving", "a", "document", "with", "no",
      "changes", "."] = false ∧
    asksNoChanges ["do", "not", "make", "any", "changes", "to", "harness", "/", "."] = false ∧
    asksNoChanges ["don't", "edit", "anything", "\n", "in", "harness", "/"] = false :=
  ⟨narrow_object_not_matched, narrow_changes_not_matched, mention_not_matched,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A request that matches somewhere still matches with any words before it. -/
theorem scan_after (pre ws : List String) (prev : Option String) (h : negatedAt ws = true) :
    scan prev (pre ++ ws) = true := by
  induction pre generalizing prev with
  | nil =>
    cases ws with
    | nil => simp [negatedAt, afterNegation] at h
    | cons w rest => simp [scan, matchesAt, h]
  | cons x xs ih => simp [scan, ih]

theorem changes_then_end_of (d k : List String) (c : String) (tail : List String)
    (hd : d ∈ detSlots) (hk : k ∈ kindSlots) (hc : c ∈ changeNouns)
    (ht : changesEnd tail = true) : changesThenEnd (d ++ k ++ c :: tail) = true := by
  simp only [detSlots, kindSlots, changeNouns, List.mem_cons, List.mem_nil_iff, or_false]
    at hd hk hc
  rcases hd with rfl | rfl | rfl | rfl | rfl <;> rcases hk with rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [dropBreaks, changesThenEnd, nounThenEnd, nounOnlyThenEnd, kinds, determiners,
      changeNouns, ht]

theorem negated_make_matched (n : List String) (v : String) (d k : List String) (c : String)
    (tail : List String) (hn : n ∈ negPrefixes) (hv : v ∈ makeVerbs) (hd : d ∈ detSlots)
    (hk : k ∈ kindSlots) (hc : c ∈ changeNouns) (ht : changesEnd tail = true) :
    negatedAt (n ++ v :: d ++ k ++ c :: tail) = true := by
  have h := changes_then_end_of d k c tail hd hk hc ht
  simp only [List.append_assoc] at h
  simp only [negPrefixes, makeVerbs, List.mem_cons, List.mem_nil_iff, or_false] at hn hv
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    simp [negatedAt, afterNegation, negations, dropBreaks, makeVerbs, h]

theorem negated_change_matched (n : List String) (v : String) (d : List String) (o : String)
    (tail : List String) (hn : n ∈ negPrefixes) (hv : isVerb v = true) (hd : d ∈ detSlots)
    (ho : o ∈ objects) (ht : ends tail = true) :
    negatedAt (n ++ v :: d ++ o :: tail) = true := by
  have hb : v ≠ "\n" := by rintro rfl; exact absurd hv (by decide +kernel)
  simp only [negPrefixes, detSlots, objects, List.mem_cons, List.mem_nil_iff, or_false] at hn hd ho
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [negatedAt, afterNegation, negations, dropBreaks, objectEnds, sourceThenObject,
      objectThenEnd,
      determiners, objects, hb, hv, ht]

/-- DR-085.9: a request that says not to change files is not pushed to change them. Whatever
comes before it, "do not change any files", "don't make any changes" and "do not make any
changes to the code" (each negation, verb and determiner the code knows), ending their clause,
turn the nudge off. -/
@[dr_claim "DR-085.c19"]
theorem no_changes_request_not_nudged :
    (∀ pre n v d o tail, n ∈ negPrefixes → isVerb v = true → d ∈ detSlots → o ∈ objects →
      ends tail = true → asksNoChanges (pre ++ n ++ v :: d ++ o :: tail) = true) ∧
    (∀ pre n v d k c tail, n ∈ negPrefixes → v ∈ makeVerbs → d ∈ detSlots → k ∈ kindSlots →
      c ∈ changeNouns → changesEnd tail = true →
      asksNoChanges (pre ++ n ++ v :: d ++ k ++ c :: tail) = true) ∧
    asksNoChanges ["explain", "how", "the", "parser", "works", ".", "do", "not", "make", "any",
      "changes", "."] = true := by
  refine ⟨fun pre n v d o tail hn hv hd ho ht => ?_, fun pre n v d k c tail hn hv hd hk hc ht => ?_,
    by decide +kernel⟩
  · have h := scan_after pre _ none (negated_change_matched n v d o tail hn hv hd ho ht)
    simpa [asksNoChanges, List.append_assoc] using h
  · have h := scan_after pre _ none (negated_make_matched n v d k c tail hn hv hd hk hc ht)
    simpa [asksNoChanges, List.append_assoc] using h

/-- The #75 witnesses on the matcher as it was: "Don't change the code style" and a bug report
that mentions "no changes" both turned the nudge off. Untagged: the claim is now proved
above. -/
theorem narrow_request_lost_nudge_before :
    asksNoChangesBefore ["fix", "the", "off-by-one", "in", "pager.py", "don't", "change", "the",
      "code", "style"] = true ∧
    asksNoChangesBefore ["fix", "the", "crash", "when", "saving", "a", "document", "with", "no",
      "changes"] = true := by decide +kernel

/-- The #76 witness on the matcher as it was: "Do not make any changes" left the nudge on. -/
theorem make_no_changes_nudged_before :
    asksNoChangesBefore ["explain", "how", "the", "parser", "works", "do", "not", "make", "any",
      "changes"] = false := by decide +kernel

/-- DR-085.10: every space other than U+0020 and every format character past ASCII is noted,
and the note names every kind there is. -/
@[dr_claim "DR-085.c20"]
theorem lookalike_spaces_noted :
    (∀ cp, cp ≠ 0x20 → isInvisible cp "Zs" = true) ∧
    (∀ cp, cp > 127 → isInvisible cp "Cf" = true) ∧
    (∀ text, named text = (invisibleKinds text).length ∧
      ∀ c k, (c, k) ∈ text → isInvisible c k = true → c ∈ invisibleKinds text) := by
  refine ⟨fun cp h => by simp [isInvisible, h], fun cp h => by simp [isInvisible, h],
    fun text => ⟨rfl, fun c k hm hi => ?_⟩⟩
  simp only [invisibleKinds, List.mem_eraseDups, List.mem_map, List.mem_filter]
  exact ⟨(c, k), ⟨hm, hi⟩, rfl⟩

/-- The #71 witness on `invisible_note` as it was: U+2009 (thin space) and the other spaces of
category Zs outside its table got no note; and of four kinds of invisible character, the note
named three. Untagged: the claim is now proved above. -/
theorem thin_space_unnoted :
    namedBefore [(0x61, false), (0x2009, false), (0x62, false)] = 0 ∧
    namedBefore [(0x200E, true), (0x200B, true), (0x2060, true), (0xFEFF, true)] = 3 := by
  decide

example :
    named [(0x61, "Ll"), (0x2009, "Zs"), (0x62, "Ll")] = 1 ∧
    named [(0x200E, "Cf"), (0x200B, "Cf"), (0x2060, "Cf"), (0xFEFF, "Cf")] = 4 := by decide

/-- DR-085.11: a tool typed as a command, exiting 127, gets the note naming the tool. -/
@[dr_claim "DR-085.c21"]
theorem tool_typed_named :
    toolTyped ["stop_process", "p1"] 127 = some "stop_process" ∧
    toolNote "stop_process" =
      "stop_process is one of your tools, not a shell command: call the stop_process tool itself."
      ∧ toolTyped ["stop_process", "p1"] 0 = none := by decide

/-- DR-085.12: a misremembered workspace path runs at the root, and the result says so,
started in the foreground or in the background. -/
@[dr_claim "DR-085.c22"]
theorem misremembered_root_said (bg : Bool) (cwd root : List String)
    (h : misremembered cwd root = true) : runsIn false bg cwd root = .root true := by
  simp [runsIn, h]

/-- The #74 witness on `run_command` as it was: started in the background, the command ran at
the root and the result did not say so. Untagged: the claim is now proved above. -/
theorem background_move_unsaid :
    runsInBefore false true ["home", "x", "other", "ws"] ["home", "x", "ws"] = .root false := by
  decide

/-- DR-085.12: any other path outside is refused, and a misremembered one never runs where it
points. -/
@[dr_claim "DR-085.c23"]
theorem other_outside_refused (bg : Bool) (cwd root : List String) :
    (misremembered cwd root = false → runsIn false bg cwd root = .refused) ∧
    runsIn false bg cwd root ≠ .given := by
  constructor
  · intro h; simp [runsIn, h]
  · unfold runsIn; cases misremembered cwd root <;> simp

/-- DR-085.13: the forms the DR lists are refused in Plan and Design. Not tagged: see
`spec/findings/Tools.md`. -/
theorem listed_writes_refused :
    changesFiles ["cat", ">", "agent.py", "<<", "EOF"] = some "> agent.py" ∧
    changesFiles ["sed", "-i", "s/a/b/", "agent.py"] = some "sed -i" ∧
    changesFiles ["perl", "-i", "-pe", "s/a/b/", "x"] = some "perl -i" ∧
    changesFiles ["cp", "a", "b"] = some "cp" ∧ changesFiles ["mv", "a", "b"] = some "mv" ∧
    changesFiles ["rm", "a"] = some "rm" ∧ changesFiles ["mkdir", "d"] = some "mkdir" ∧
    changesFiles ["touch", "f"] = some "touch" ∧ changesFiles ["tee", "f"] = some "tee" ∧
    changesFiles ["patch", "-p1"] = some "patch" ∧
    changesFiles ["git", "commit", "-m", "x"] = some "git commit" ∧
    changesFiles ["ls", ">", "/dev/null"] = none := by decide +kernel

/-- DR-085.13: Python that writes from inside a script is not caught; writing the script is. -/
@[dr_claim "DR-085.c24"]
theorem script_gap_as_documented :
    changesFiles ["python3", "tool.py"] = none ∧
    changesFiles ["cat", ">", "tool.py", "<<", "EOF"] = some "> tool.py" := by decide +kernel

/-- DR-085.14 (withdrawn): no write tool warns that a function is no longer defined. -/
@[dr_claim "DR-085.c25"]
theorem removed_function_warning_absent : removedFunctionWarning = false := rfl

/-- DR-085.15: the Design prompt says the reply is the note and not a file, and Design's
refusal says the same. -/
@[dr_claim "DR-085.c26"]
theorem design_note_is_reply :
    designPromptNotAFile = true ∧ "design" ∈ readsOnlyStages ∧ "plan" ∈ readsOnlyStages ∧
      has (readingRefusal "Design" "> DESIGN.md") "Your design note is your reply" ∧
      has (readingRefusal "Plan" "rm") "put the change in the plan" := by decide +kernel

/-- DR-085.17: exactly the seven devices are allowed; `/dev/tcp/…` is not among them. -/
@[dr_claim "DR-085.c27"]
theorem harmless_devices :
    harmlessDevices.length = 7 ∧ "/dev/null" ∈ harmlessDevices ∧ "/dev/urandom" ∈ harmlessDevices
      ∧ "/dev/tcp/example.org/80" ∉ harmlessDevices ∧ "/dev/sda" ∉ harmlessDevices := by
  decide

/-- DR-085.18: at most three suggestions, each a module (`<leading parts>.py`) or a file or
folder named like the last part; the DR's two examples. -/
@[dr_claim "DR-085.c28"]
theorem near_names (files dirs walk : List (List String)) (given : List String) :
    (suggestions files dirs walk given).length ≤ 3 ∧
    suggestions [["harness", "llm.py"]] [["harness"]] [[], ["harness"]]
      ["harness", "llm", "chat.py"] = [["harness", "llm.py"]] ∧
    suggestions [["agent.py"]] [["fab"]] [[], ["fab"]] ["fab", "agent.py"] = [["agent.py"]] := by
  refine ⟨List.length_take_le _ _, by decide +kernel, by decide +kernel⟩

end AutoSE.Tools.Slips
