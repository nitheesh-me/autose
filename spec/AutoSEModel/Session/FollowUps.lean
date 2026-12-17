/-
Suggested follow-ups (DR-063): `suggest_follow_ups` and its rules (`src/logic/followups.py`),
`App.follow_ups` and `/next` (`src/tui/app.py`, `src/tui/commands.py`), and the turn payload
(`src/gui/payloads.py`).

Abstractions. Text is ASCII: Python's `str.split`/`strip`, `\w`, `\d` and `casefold` are their
ASCII cases here. A turn carries what the code computes from its answer and its changed paths:
`_proposes_a_change(answer)`, `_mentioned_paths(answer)` with each path's `_name`,
`_MENTIONED_FUNCTION.findall(answer)`, and per changed path `_is_test`, `_is_code` and `_name`.
All but `findall` are mirrored on their own below, the patterns on `AutoSE.Regex`, and the tests
check each against the code. A route step is `(kind, title, stage.title())`. Everything else —
`_RECORD_NUMBER` (`\bDR-\d+`), `_shorten`, the carry-on preamble, the picking — is mirrored.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude
import AutoSEModel.Regex
import AutoSEModel.Session.Store
import AutoSEModel.Session.Steps

namespace AutoSE.Session.FollowUps

/-! ### Text helpers -/

/-- Python's whitespace (`str.isspace`, what `str.split()` and `\s` read): Unicode. -/
def isWs (c : Char) : Bool := Py.Str.isSpaceChar c
/-- `\w` in a `str` pattern: Unicode. -/
def isWord (c : Char) : Bool := Py.Str.isalnumChar c || c == '_'
/-- `\d` in a `str` pattern: a Unicode decimal digit. -/
def isDecimal (c : Char) : Bool := Py.Str.inRanges Py.Unicode.decimalRanges c

def lstrip (s : List Char) : List Char := s.dropWhile isWs
def strip (s : List Char) : List Char := (lstrip (lstrip s).reverse).reverse

/-- `s.split()`, the current word carried reversed. -/
def words : List Char → List Char → List (List Char)
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | c :: cs, cur =>
    if isWs c then (if cur.isEmpty then words cs [] else cur.reverse :: words cs [])
    else words cs (c :: cur)

/-- `" ".join(s.split())`. -/
def joinWords (s : List Char) : List Char := List.intercalate [' '] (words s [])

/-- `str.lower()`: Unicode. -/
def lower (s : List Char) : List Char := (Py.Str.lower (String.ofList s)).toList

def isInfix (needle hay : List Char) : Bool :=
  (List.range (hay.length + 1)).any (fun i => needle.isPrefixOf (hay.drop i))

/-- The length of a `\bDR-\d+` match starting here (`prev`: the character before is a word
character). -/
def recLen (prev : Bool) : List Char → Option Nat
  | 'D' :: 'R' :: '-' :: d :: rest =>
    if !prev && isDecimal d then some (4 + (rest.takeWhile isDecimal).length) else none
  | _ => none

/-- `_RECORD_NUMBER.search(s) is not None`. -/
def hasRec (prev : Bool) : List Char → Bool
  | [] => false
  | c :: cs => (recLen prev (c :: cs)).isSome || hasRec (isWord c) cs

def recordWords : List Char := "the decision record".toList

/-- `_RECORD_NUMBER.sub("the decision record", s)`, scanning with fuel. -/
def subRec : Nat → Bool → List Char → List Char
  | 0, _, s => s
  | _ + 1, _, [] => []
  | f + 1, prev, c :: cs =>
    match recLen prev (c :: cs) with
    | some n => recordWords ++ subRec f true ((c :: cs).drop n)
    | none => c :: subRec f (isWord c) cs

/-- `_without_record_numbers`. -/
@[py_mirror "logic.followups._without_record_numbers"]
def withoutRecordNumbers (s : List Char) : List Char := subRec (s.length + 1) false s

def stripEnd (cs : List Char) (s : List Char) : List Char :=
  (s.reverse.dropWhile (fun c => cs.contains c)).reverse

def lastSpace (s : List Char) : Option Nat :=
  ((List.range s.length).reverse).find? (fun i => s[i]? == some ' ')

/-- `_shorten(text, limit)`. -/
@[py_mirror "logic.followups._shorten"]
def shorten (text : List Char) (limit : Nat) : List Char :=
  let flat := joinWords text
  if flat.length ≤ limit then flat
  else
    let cut := flat.take (limit - 1)
    let cut := if (cut.drop (limit / 2)).contains ' ' then
        (match lastSpace cut with | some i => cut.take i | none => cut) else cut
    stripEnd " ,;:.-—–".toList cut ++ ['…']

/-! ### The turn and the candidates -/

structure Req where
  id : String
  status : String
  description : String
  evidence : String
  deriving DecidableEq, Repr

structure Changed where
  path : String
  name : String
  isTest : Bool
  isCode : Bool
  deriving DecidableEq, Repr

structure RouteStep where
  kind : String
  title : String
  /-- `stage.title()`. -/
  stageTitle : String
  deriving DecidableEq, Repr

structure TurnF where
  prompt : String
  answer : String
  stopReason : String
  requirements : List Req := []
  route : List RouteStep := []
  changes : List Changed := []
  undoneAny : Bool := false
  /-- `_proposes_a_change(answer)`. -/
  proposes : Bool := false
  /-- `_mentioned_paths(answer)`: each path with its `_name`. -/
  mentioned : List (String × String) := []
  /-- `_MENTIONED_FUNCTION.findall(answer)`, each with its last dotted part. -/
  functions : List (String × String) := []
  deriving DecidableEq, Repr

def TurnF.succeeded (t : TurnF) : Bool := t.stopReason == "completed"

abbrev FollowUp := String × String

def lead : String :=
  "Carry on with this request from where the last run stopped. Some of it may already be done, so look at the files first."

def carryOn : String := lead ++ "\n\n"

def stoppedBy : List String :=
  ["cancelled", "round_cap", "attempts_exhausted", "time_budget_exhausted"]

/-- The carried-on request with every leading preamble removed. -/
def stripLead : Nat → List Char → List Char
  | 0, s => s
  | f + 1, s => if lead.toList.isPrefixOf s then stripLead f (lstrip (s.drop lead.length)) else s

/-- `_last_stage`: the last stage the route started, by its title or else its name. -/
@[py_mirror "logic.followups._last_stage"]
def lastStage (route : List RouteStep) : String :=
  match route.reverse.find? (·.kind == "stage") with
  | some r => if r.title == "" then r.stageTitle else r.title
  | none => ""

/-- `_what_failed`. -/
@[py_mirror "logic.followups._what_failed"]
def whatFailed (t : TurnF) : String :=
  if t.stopReason == "stage_failed" then
    let st := lastStage t.route
    if st == "" then "a step failed" else "the " ++ st ++ " step failed"
  else match t.stopReason with
    | "empty_answer" => "the model's reply was empty"
    | "output_budget_exhausted" => "the model ran out of room to answer"
    | "stalled" => "it went in circles"
    | "context_thrashing" => "the context window was too small"
    | "no_result" => "nothing was produced"
    | r =>
      let plain := String.ofList (r.toList.map (fun c => if c == '_' then ' ' else c))
      if plain == "" then "it failed" else plain

/-- `_after_a_stop`. -/
@[py_mirror "logic.followups._after_a_stop"]
def afterAStop (t : TurnF) : List FollowUp :=
  if t.succeeded then []
  else if stoppedBy.contains t.stopReason then
    [("Carry on from where it stopped",
      carryOn ++ String.ofList (stripLead (t.prompt.length + 1) t.prompt.toList))]
  else [("Try again: " ++ whatFailed t, t.prompt)]

/-- `VALIDATE_STATUSES` (`requirements.py`): the statuses only a check's verdict sets. -/
def validateStatuses : List String := ["Verified", "Failed", "Unverified"]

/-- Did any requirement get a check's verdict? Since DR-083 craft and forge end at Execute, so
usually none did. -/
def checked (t : TurnF) : Bool := t.requirements.any (validateStatuses.contains ·.status)

/-- The statuses `_unmet_requirements` treats as finished: with no check, `Implemented` too. -/
def finished (t : TurnF) : List String :=
  if checked t then ["Verified", "Failed"] else ["Verified", "Failed", "Implemented"]

/-- The requirements `_unmet_requirements` looks at, before the cut to two. -/
def chosen (t : TurnF) : List Req :=
  t.requirements.filter (·.status == "Failed") ++
    (if t.succeeded then
      t.requirements.filter (fun r => !(finished t).contains r.status) else [])

def flatStr (s : String) : String := String.ofList (joinWords s.toList)

/-- `_unmet_requirements`. -/
@[py_mirror "logic.followups._unmet_requirements"]
def unmetRequirements (t : TurnF) : List FollowUp :=
  ((chosen t).take 2).filterMap fun r =>
    let d := flatStr r.description
    if d == "" then none
    else
      let e := flatStr r.evidence
      let p := if r.status == "Failed" then
          "Finish this requirement, which did not pass its check last time: " ++ d ++
            (if e == "" then "" else "\n\nWhat was wrong: " ++ e)
        else if checked t then "Finish this requirement, which was never checked last time: " ++ d
        else "Finish this requirement, which was left unfinished last time: " ++ d
      let ident := if (String.ofList (strip r.id.toList)) == "" then "this"
        else String.ofList (strip r.id.toList)
      some ("Finish " ++ ident ++ ": " ++ String.ofList (d.toList.filter (· != '`')), p)

/-- The file `_after_changes` explains: the main source file, or else the first test file that
is not a decision record (#56). -/
def explained (t : TurnF) : Option Changed :=
  let paths := t.changes.filter (·.path != "")
  let sources := paths.filter (fun c => !c.isTest && !hasRec false c.path.toList)
  match sources.find? (·.isCode) with
  | some c => some c
  | none => match sources.head? with
    | some c => some c
    | none => (paths.filter (fun c => c.isTest && !hasRec false c.path.toList)).head?

/-- `_after_changes`. -/
@[py_mirror "logic.followups._after_changes"]
def afterChanges (t : TurnF) : List FollowUp :=
  let paths := t.changes.filter (·.path != "")
  if paths.isEmpty then []
  else
    let tests := paths.filter (·.isTest)
    let sources := paths.filter (fun c => !c.isTest && !hasRec false c.path.toList)
    let main := match sources.find? (·.isCode) with
      | some c => some c
      | none => sources.head?
    let mainCode := match main with | some c => c.isCode | none => false
    (if t.succeeded then
      (if mainCode && tests.isEmpty then
        match main with
        | some c => [("Add tests for " ++ c.name, "Add tests for " ++ c.path ++ ".")]
        | none => []
       else []) ++
      (if !tests.isEmpty || mainCode then
        [("Run the tests", "Run the tests and tell me if anything fails.")] else [])
    else []) ++
    (match explained t with
     | some c => [("Explain what you changed in " ++ c.name,
                   "Explain what you changed in " ++ c.path ++ ", and why.")]
     | none => [])

/-- `_after_changes` before #56, untagged: only a source file was explained. -/
def afterChangesBefore (t : TurnF) : List FollowUp :=
  let paths := t.changes.filter (·.path != "")
  if paths.isEmpty then []
  else
    let tests := paths.filter (·.isTest)
    let sources := paths.filter (fun c => !c.isTest && !hasRec false c.path.toList)
    let main := match sources.find? (·.isCode) with
      | some c => some c
      | none => sources.head?
    let mainCode := match main with | some c => c.isCode | none => false
    (if t.succeeded then
      (if mainCode && tests.isEmpty then
        match main with
        | some c => [("Add tests for " ++ c.name, "Add tests for " ++ c.path ++ ".")]
        | none => []
       else []) ++
      (if !tests.isEmpty || mainCode then
        [("Run the tests", "Run the tests and tell me if anything fails.")] else [])
    else []) ++
    (match main with
     | some c => [("Explain what you changed in " ++ c.name,
                   "Explain what you changed in " ++ c.path ++ ", and why.")]
     | none => [])

/-- `_after_an_answer`. -/
@[py_mirror "logic.followups._after_an_answer"]
def afterAnAnswer (t : TurnF) : List FollowUp :=
  if !t.succeeded || !t.changes.isEmpty || t.undoneAny || t.answer == "" then []
  else if t.proposes then [("Make this change", "Make the change you proposed in your last answer.")]
  else
    let asked := lower t.prompt.toList
    let path := t.mentioned.find? (fun pn =>
      !isInfix (lower pn.2.toList) asked && !hasRec false pn.1.toList)
    let fn := t.functions.find? (fun f => !isInfix (lower f.2.toList) asked)
    (match path with
     | some (p, n) => [("Walk me through " ++ n, "Walk me through " ++ p ++ ": what it does and how it fits in.")]
     | none => []) ++
    (match fn with
     | some (f, _) => [("Show where " ++ f ++ " is used", "Show me where " ++ f ++ " is used, and why.")]
     | none => [])

/-- `_pick`: label cleaned and shortened, prompt stripped; empty ones and any whose label or
prompt was seen (case-folded) are dropped; at most three. -/
def cleanLabel (l : String) : List Char := shorten (withoutRecordNumbers l.toList) 56

/-- `_pick`, with `n` suggestions already chosen. -/
@[py_mirror "logic.followups._pick"]
def pick : List FollowUp → List (List Char) → Nat → List FollowUp
  | [], _, _ => []
  | (l, p) :: rest, seen, n =>
    let label := cleanLabel l
    let prompt := strip p.toList
    if label.isEmpty || prompt.isEmpty then pick rest seen n
    else if seen.contains (lower label) || seen.contains (lower prompt) then pick rest seen n
    else
      let out := (String.ofList label, String.ofList prompt)
      if n + 1 ≥ 3 then [out]
      else out :: pick rest (lower label :: lower prompt :: seen) (n + 1)

/-- `suggest_follow_ups`. -/
@[py_mirror "logic.followups.suggest_follow_ups"]
def suggest (t : TurnF) : List FollowUp :=
  pick (afterAStop t ++ unmetRequirements t ++ afterChanges t ++ afterAnAnswer t) [] 0

/-! ### The path predicates and the answer heuristics

`_is_test`, `_is_code` and `_name` read a path as `PurePosixPath` does: the parts between `/`,
without empty and `.` parts; `stem` and `suffix` split the name at its last dot when that dot
is neither its first nor its last character (Python 3.11 to 3.13). `_proposes_a_change` and
`_mentioned_paths` run their patterns on `AutoSE.Regex`. -/

/-- The parts of a path, as `PurePosixPath(path).parts` without the root. -/
def pathParts (p : String) : List String := (p.splitOn "/").filter fun c => c != "" && c != "."

/-- `PurePosixPath(path).name`. -/
def pathName (p : String) : String := (pathParts p).getLast?.getD ""

/-- `(stem, suffix)` of a name. -/
def splitExt (name : String) : String × String :=
  let cs := name.toList
  match cs.reverse.findIdx? (· == '.') with
  | some k =>
    let i := cs.length - 1 - k
    if 0 < i && i + 1 < cs.length then (String.ofList (cs.take i), String.ofList (cs.drop i))
    else (name, "")
  | none => (name, "")

/-- `_TEST_DIRECTORIES`. -/
def testDirectories : List String := ["test", "tests", "testing", "spec", "specs", "__tests__"]

/-- `_CODE_SUFFIXES`, sorted. -/
def codeSuffixes : List String :=
  [".c", ".cc", ".cjs", ".cpp", ".cs", ".dart", ".ex", ".exs", ".go", ".h", ".hpp", ".java",
   ".js", ".jsx", ".kt", ".lua", ".mjs", ".php", ".py", ".pyi", ".rb", ".rs", ".scala", ".sh",
   ".swift", ".ts", ".tsx"]

/-- `_is_test`: in a test folder, or named as a test is. -/
@[py_mirror "logic.followups._is_test"]
def isTestPath (p : String) : Bool :=
  let name := lower (pathName p).toList
  let stem := name.takeWhile (· != '.')
  let pureStem := (splitExt (pathName p)).1
  (pathParts p).dropLast.any (fun d => testDirectories.contains (String.ofList (lower d.toList)))
    || "test_".toList.isPrefixOf stem || "_test".toList.isSuffixOf stem
    || "_spec".toList.isSuffixOf stem
    || isInfix ".test.".toList name || isInfix ".spec.".toList name
    || name == "conftest.py".toList
    || pureStem.endsWith "Test" || pureStem.endsWith "Tests"

/-- `_is_code`: a suffix a test could be written for. -/
@[py_mirror "logic.followups._is_code"]
def isCodePath (p : String) : Bool :=
  codeSuffixes.contains (String.ofList (lower (splitExt (pathName p)).2.toList))

/-- `_name`: the file's name, or the path when it has none. -/
@[py_mirror "logic.followups._name"]
def nameOf (p : String) : String :=
  let n := pathName p
  if n == "" then p else n

/-- A changed path as `_after_changes` sees it. -/
def changedOf (p : String) : Changed := ⟨p, nameOf p, isTestPath p, isCodePath p⟩

open AutoSE.Regex in
/-- `_MENTIONED_PATH`. -/
def mentionedPathRe : Re :=
  let wdd := fun c => isWord c || c == '.' || c == '-'
  .cat [.notBehind (fun c => isWord c || c == '/' || c == '.' || c == '-'),
        .star (.cat [.plus (.cls wdd), .lit ['/']]),
        .cls (fun c => isWord c || c == '-'),
        .star (.cls wdd),
        .lit ['.'],
        .words (codeSuffixes.map fun s => String.ofList (s.toList.drop 1)),
        .notAhead (fun c => isWord c || c == '/' || c == '-')]

/-- `_mentioned_paths`: each match in code formatting, or with a folder in it. -/
@[py_mirror "logic.followups._mentioned_paths"]
def mentionedPaths (text : String) : List String :=
  let s := text.toList.toArray
  (Regex.findAll mentionedPathRe s).filterMap fun (a, b) =>
    let found := (s.extract a b).toList
    let quoted := a != 0 && s[a - 1]? == some '`' && s[b]? == some '`'
    if quoted || found.contains '/' then some (String.ofList found) else none

open AutoSE.Regex in
/-- `_PROPOSES_A_CHANGE`, in lower case (it is matched with `re.IGNORECASE`). -/
def proposesRe : Re :=
  let w := fun (ws : List String) => Re.cat [.wordB, .words ws, .wordB]
  .alts [
    .cat [.wordB, .words ["would you like", "do you want", "shall i", "should i", "want me to"],
          .wordB, .rep (.cls fun c => c != '.' && c != '?' && c != '\n') 0 (some 80) false,
          w ["change", "fix", "apply", "update", "add", "make", "implement", "edit", "rename",
             "remove", "refactor", "write"]],
    .cat [.wordB, .lit ['i'], .opt (.alts [.lit " would".toList,
            .seq (.cls fun c => c == '\'' || c == '’') (.lit ['d'])]),
          .lit [' '], .words ["suggest", "recommend", "propose"], .wordB],
    .cat [.wordB, .lit "you ".toList,
          .words ["could", "should", "can", "might want to", "may want to"], .lit [' '],
          .words ["change", "replace", "add", "update", "rename", "remove", "move", "wrap",
                  "guard", "fix", "edit", "refactor", "switch"], .wordB],
    .cat [.wordB, .lit "to fix ".toList, .words ["this", "it", "that"], .wordB],
    .cat [.wordB, .words ["change", "replace"], .lit " `".toList,
          .plus (.cls fun c => c != '`' && c != '\n'), .lit "` ".toList, .words ["to", "with"],
          .wordB],
    .cat [.wordB, .lit "here".toList, .words ["'s", " is"], .lit [' '], .words ["a", "the"],
          .lit [' '], .words ["fix", "patch", "change"], .wordB]]

/-- `_proposes_a_change`: a diff, or an offer to change code in an answer that names some. -/
@[py_mirror "logic.followups._proposes_a_change"]
def proposesAChange (answer : String) : Bool :=
  isInfix "```diff".toList answer.toList ||
    (answer.toList.contains '`' && Regex.foundIgnoringCase proposesRe answer)

/-! ### DR-063 -/

/-- Every attribute of a turn `followups.py` reads (`turn.<name>`), and the modules it
imports (checked against the source by `tests/model`). -/
def turnAttributesRead : List String :=
  ["answer", "changes", "prompt", "requirements", "route", "stop_reason", "succeeded", "undone"]

def followupsImports : List String :=
  ["__future__", "re", "collections.abc", "dataclasses", "pathlib", "typing", "requirements",
   "session", "settings"]

/-- DR-063.c1: the rules read only fields a stored turn also has (`succeeded` is derived from
`stop_reason` on both), and the module imports nothing that could reach a model. The mirror
`suggest` is a function of a `TurnF` alone. -/
@[dr_claim "DR-063.c1"]
theorem reads_only_stored_fields :
    (∀ a ∈ turnAttributesRead, a ∈ Store.storedTurnKeys ∨ a = "succeeded") ∧
    (∀ m ∈ followupsImports, m ≠ "inference" ∧ m ≠ "inference.base" ∧ m ≠ "classifier") := by
  decide +kernel

theorem lstrip_cons_ne {c : Char} (h : isWs c = false) (s : List Char) :
    lstrip (c :: s) = c :: s := by simp [lstrip, List.dropWhile, h]

theorem lstrip_eq_nil : ∀ (s : List Char), lstrip s = [] → ∀ c ∈ s, isWs c = true
  | [], _, c, hc => by simp at hc
  | a :: s, h, c, hc => by
    unfold lstrip at h
    simp only [List.dropWhile] at h
    split at h
    · rename_i ha
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact ha
      · exact lstrip_eq_nil s h c hc
    · cases h

theorem strip_ne_nil (s : List Char) (c : Char) (hc : c ∈ s) (hw : isWs c = false) :
    strip s ≠ [] := by
  intro h
  unfold strip at h
  have h1 := lstrip_eq_nil _ (List.reverse_eq_nil_iff.mp h)
  -- `lstrip s` keeps `c` or something after it that is not whitespace
  have : ∃ d ∈ lstrip s, isWs d = false := by
    clear h h1
    induction s with
    | nil => simp at hc
    | cons a s ih =>
      by_cases ha : isWs a = true
      · have : lstrip (a :: s) = lstrip s := by simp [lstrip, List.dropWhile, ha]
        rw [this]
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · rw [ha] at hw; cases hw
        · exact ih hc
      · have ha' : isWs a = false := by simpa using ha
        exact ⟨a, by rw [lstrip_cons_ne ha']; simp, ha'⟩
  obtain ⟨d, hd, hdw⟩ := this
  have := h1 d (List.mem_reverse.mpr hd)
  rw [hdw] at this; cases this

theorem pick_head (l p : String) (rest : List FollowUp) (seen : List (List Char))
    (hl : cleanLabel l ≠ []) (hp : strip p.toList ≠ [])
    (hs : seen.contains (lower (cleanLabel l)) = false)
    (hs' : seen.contains (lower (strip p.toList)) = false) (n : Nat) :
    (pick ((l, p) :: rest) seen n).head? =
      some (String.ofList (cleanLabel l), String.ofList (strip p.toList)) := by
  have h1 : (cleanLabel l).isEmpty = false := by cases h : cleanLabel l <;> simp_all
  have h2 : (strip p.toList).isEmpty = false := by cases h : strip p.toList <;> simp_all
  simp only [pick, h1, h2, hs, hs', Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

theorem words_ne_nil : ∀ (s cur : List Char), cur ≠ [] →
    ∃ w ws, words s cur = w :: ws ∧ w ≠ []
  | [], cur, h => ⟨cur.reverse, [], by simp [words, h], by simpa using h⟩
  | c :: cs, cur, h => by
    unfold words
    split
    · have : cur.isEmpty = false := by cases cur <;> simp_all
      simp only [this, Bool.false_eq_true, ↓reduceIte]
      exact ⟨cur.reverse, _, rfl, by simpa using h⟩
    · exact words_ne_nil cs (c :: cur) (by simp)

theorem joinWords_ne_nil (c : Char) (s : List Char) (h : isWs c = false) :
    joinWords (c :: s) ≠ [] := by
  unfold joinWords
  have : words (c :: s) [] = words s [c] := by simp [words, h]
  rw [this]
  obtain ⟨w, ws, hw, hne⟩ := words_ne_nil s [c] (by simp)
  rw [hw]
  cases ws with
  | nil => simpa using hne
  | cons x xs => simp [List.intercalate_cons_cons, hne]

theorem shorten_ne_nil (c : Char) (s : List Char) (n : Nat) (h : isWs c = false) :
    shorten (c :: s) n ≠ [] := by
  unfold shorten
  simp only
  split
  · exact joinWords_ne_nil c s h
  · simp

theorem carry_label : cleanLabel "Carry on from where it stopped" =
    "Carry on from where it stopped".toList := by decide +kernel

/-- DR-063.c2: a run stopped by the person or a limit is first offered "Carry on from where it
stopped"; any other failure (with a request to repeat) "Try again: <what failed>", where what
failed is in words: no `snake_case` reason is shown as it is. -/
@[dr_claim "DR-063.c2"]
theorem stop_or_try_again_first (t : TurnF) (hs : t.succeeded = false) :
    (stoppedBy.contains t.stopReason = true →
      (suggest t).head?.map (·.1) = some "Carry on from where it stopped") ∧
    (stoppedBy.contains t.stopReason = false → ∀ c ∈ t.prompt.toList, isWs c = false →
      (suggest t).head?.map (·.1) =
        some (String.ofList (cleanLabel ("Try again: " ++ whatFailed t)))) ∧
    (t.stopReason ≠ "stage_failed" → '_' ∉ (whatFailed t).toList) := by
  refine ⟨fun h => ?_, fun h c hc hw => ?_, fun h => ?_⟩
  · simp only [suggest, afterAStop, hs, h, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
      List.cons_append]
    rw [pick_head _ _ _ _ (by rw [carry_label]; simp) ?_ (by simp) (by simp)]
    · simp [carry_label]
    · apply strip_ne_nil _ 'C' (by simp [carryOn, lead]) (by decide)
  · simp only [suggest, afterAStop, hs, h, Bool.false_eq_true, ↓reduceIte, List.singleton_append,
      List.cons_append]
    have hl : cleanLabel ("Try again: " ++ whatFailed t) ≠ [] := by
      have hw : withoutRecordNumbers ("Try again: " ++ whatFailed t).toList =
          'T' :: subRec ("Try again: " ++ whatFailed t).toList.length (isWord 'T')
            ("ry again: " ++ whatFailed t).toList := by
        simp [withoutRecordNumbers, subRec, recLen]
      unfold cleanLabel
      rw [hw]
      exact shorten_ne_nil _ _ _ (by decide)
    rw [pick_head _ _ _ _ hl (strip_ne_nil _ c hc hw) (by simp) (by simp)]
    rfl
  · unfold whatFailed
    simp only [beq_iff_eq, h, ↓reduceIte]
    split <;> try decide
    split
    · decide
    · rename_i hne
      simp only [String.toList_ofList, List.mem_map, not_exists, not_and]
      intro x _ hx
      split at hx <;> simp_all

/-- The part of DR-063.c3 that still holds: at most two requirement suggestions, each from a
requirement marked Failed, or — only in a run that completed — one not finished; a stopped run
suggests no unfinished one. Since DR-083 "not finished" leaves out `Implemented` when no check
ran (see `implemented_never_verified_not_suggested_before`). -/
theorem requirement_suggestions (t : TurnF) :
    (unmetRequirements t).length ≤ 2 ∧
    (∀ r ∈ (chosen t).take 2, r.status = "Failed" ∨
      (t.succeeded = true ∧ (finished t).contains r.status = false)) ∧
    (t.succeeded = false → ∀ r ∈ chosen t, r.status = "Failed") := by
  refine ⟨?_, fun r hr => ?_, fun hs r hr => ?_⟩
  · unfold unmetRequirements
    exact Nat.le_trans (List.length_filterMap_le _ _)
      (by simp only [List.length_take]; exact Nat.min_le_left _ _)
  · have := List.mem_of_mem_take hr
    unfold chosen at this
    simp only [List.mem_append, List.mem_filter, beq_iff_eq] at this
    rcases this with ⟨_, h⟩ | h
    · exact Or.inl h
    · split at h
      · rename_i hs
        simp only [List.mem_filter, Bool.not_eq_eq_eq_not, Bool.not_true] at h
        exact Or.inr ⟨hs, h.2⟩
      · simp at h
  · unfold chosen at hr
    simp only [hs, Bool.false_eq_true, ↓reduceIte, List.append_nil, List.mem_filter,
      beq_iff_eq] at hr
    exact hr.2

/-- Before #66: DR-063.c3 said "in a run that completed, requirements it never verified" are
suggested. Since the follow-up change for DR-083, a completed run where no check ran suggests
nothing for a requirement left `Implemented`, although nothing verified it. Kept as the record of
the finding. -/
theorem implemented_never_verified_not_suggested_before :
    unmetRequirements { prompt := "add a date parser", answer := "Done.",
                        stopReason := "completed",
                        requirements := [⟨"R1", "Implemented", "parse dates", ""⟩] } = [] := by
  decide +kernel

/-- A completed run with no check, one requirement R1 left in `status`. -/
def completedUnchecked (status : String) : TurnF :=
  { prompt := "add a date parser", answer := "Done.", stopReason := "completed",
    requirements := [⟨"R1", status, "parse dates", ""⟩] }

/-- DR-063 (amended, #66): at most two requirement suggestions, each from a requirement marked
Failed or, in a run that completed, one not finished, and none unfinished after a stop
(`requirement_suggestions`). When no check ran, `Implemented` counts as finished: a completed
run offers "Finish R1" for a requirement left `In Progress`, not for one left `Implemented`. -/
@[dr_claim "DR-063.c3"]
theorem unchecked_run_suggests_unfinished (t : TurnF) :
    ((unmetRequirements t).length ≤ 2 ∧
      (∀ r ∈ (chosen t).take 2, r.status = "Failed" ∨
        (t.succeeded = true ∧ (finished t).contains r.status = false)) ∧
      (t.succeeded = false → ∀ r ∈ chosen t, r.status = "Failed")) ∧
    unmetRequirements (completedUnchecked "Implemented") = [] ∧
    (unmetRequirements (completedUnchecked "In Progress")).map (·.1) =
      ["Finish R1: parse dates"] :=
  ⟨requirement_suggestions t, implemented_never_verified_not_suggested_before, by decide +kernel⟩

/-- The #56 witness before the fix, untagged: a run that completed having changed only a test
file was offered "Run the tests" and nothing else, because the file to explain was drawn from
the non-test files only. -/
theorem tests_only_run_gets_no_explain_before :
    afterChangesBefore
      { prompt := "add a test for the parser", answer := "Added one.", stopReason := "completed",
        changes := [⟨"tests/test_parser.py", "test_parser.py", true, true⟩] } =
      [("Run the tests", "Run the tests and tell me if anything fails.")] := by
  decide +kernel

theorem explained_some (t : TurnF) (c : Changed) (hc : c ∈ t.changes) (hp : c.path ≠ "")
    (hr : hasRec false c.path.toList = false) : (explained t).isSome := by
  unfold explained
  simp only
  split
  · rfl
  · split
    · rfl
    · rename_i hnone
      cases ht : c.isTest
      · have : c ∈ (t.changes.filter (·.path != "")).filter
            (fun c => !c.isTest && !hasRec false c.path.toList) := by
          simp [ht, hr]; exact ⟨hc, hp⟩
        rw [List.head?_eq_none_iff] at hnone; simp [hnone] at this
      · cases h : ((t.changes.filter (·.path != "")).filter
            (fun c => c.isTest && !hasRec false c.path.toList)).head? with
        | some _ => rfl
        | none =>
          have : c ∈ (t.changes.filter (·.path != "")).filter
              (fun c => c.isTest && !hasRec false c.path.toList) := by
            simp [ht, hr]; exact ⟨hc, hp⟩
          rw [List.head?_eq_none_iff] at h; simp [h] at this

/-- DR-063.c4: "Explain what you changed in <file>" "whatever the ending" for files still
changed. Whenever a still-changed file, test or not, is not a decision record, `_after_changes`
offers to explain one, whether or not the run completed; and the #56 input now gets it. -/
@[dr_claim "DR-063.c4"]
theorem explain_whatever_the_ending (t : TurnF) (c : Changed) (hc : c ∈ t.changes)
    (hp : c.path ≠ "") (hk : hasRec false c.path.toList = false) :
    ∃ e : Changed, ("Explain what you changed in " ++ e.name,
          "Explain what you changed in " ++ e.path ++ ", and why.") ∈ afterChanges t := by
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp (explained_some t c hc hp hk)
  refine ⟨e, ?_⟩
  have hne : (t.changes.filter (·.path != "")).isEmpty = false := by
    cases h : (t.changes.filter (·.path != "")) with
    | nil => have : c ∈ t.changes.filter (·.path != "") := by simp [hc, hp]
             simp [h] at this
    | cons _ _ => rfl
  simp only [afterChanges, hne, he]
  simp

/-- The same input now: "Run the tests", then "Explain what you changed in test_parser.py". -/
theorem tests_only_run_explained :
    suggest { prompt := "add a test for the parser", answer := "Added one.",
              stopReason := "completed",
              changes := [⟨"tests/test_parser.py", "test_parser.py", true, true⟩] } =
      [("Run the tests", "Run the tests and tell me if anything fails."),
       ("Explain what you changed in test_parser.py",
        "Explain what you changed in tests/test_parser.py, and why.")] := by
  decide +kernel

/-- DR-063.c5: an answer that offers no change and names nothing the request did not gets no
suggestion at all. -/
@[dr_claim "DR-063.c5"]
theorem nothing_rather_than_vague (t : TurnF) :
    (t.proposes = false →
      (∀ pn ∈ t.mentioned, isInfix (lower pn.2.toList) (lower t.prompt.toList) = true ∨
        hasRec false pn.1.toList = true) →
      (∀ f ∈ t.functions, isInfix (lower f.2.toList) (lower t.prompt.toList) = true) →
      afterAnAnswer t = []) ∧ True := by
  refine ⟨fun hp hpath hfn => ?_, trivial⟩
  unfold afterAnAnswer
  split
  · rfl
  · simp only [hp, Bool.false_eq_true, ↓reduceIte]
    have e1 : t.mentioned.find? (fun pn => !isInfix (lower pn.2.toList) (lower t.prompt.toList)
        && !hasRec false pn.1.toList) = none := by
      rw [List.find?_eq_none]; intro x hx
      rcases hpath x hx with h | h <;> simp [h]
    have e2 : t.functions.find? (fun f => !isInfix (lower f.2.toList)
        (lower t.prompt.toList)) = none := by
      rw [List.find?_eq_none]; intro x hx; simp [hfn x hx]
    simp [e1, e2]

/-- The pick: its outputs, with the facts DR-063.c6 asks of them. -/
theorem pick_spec : ∀ (cs : List FollowUp) (seen : List (List Char)) (n : Nat), n < 3 →
    (pick cs seen n).length ≤ 3 - n ∧
    (∀ o ∈ pick cs seen n, o.1 ≠ "" ∧ o.2 ≠ "" ∧
      seen.contains (lower o.1.toList) = false ∧ seen.contains (lower o.2.toList) = false ∧
      ∃ c ∈ cs, o.2 = String.ofList (strip c.2.toList) ∧
        o.1 = String.ofList (cleanLabel c.1)) ∧
    (pick cs seen n).Pairwise (fun a b => lower a.1.toList ≠ lower b.1.toList ∧
      lower a.2.toList ≠ lower b.2.toList ∧ lower a.1.toList ≠ lower b.2.toList ∧
      lower a.2.toList ≠ lower b.1.toList)
  | [], _, _, _ => by simp [pick]
  | (l, p) :: rest, seen, n, hn => by
    have ih := pick_spec rest seen n hn
    unfold pick
    simp only
    split
    · refine ⟨ih.1, fun o ho => ?_, ih.2.2⟩
      obtain ⟨a, b, c, d, e, he, h1, h2⟩ := ih.2.1 o ho
      exact ⟨a, b, c, d, e, List.mem_cons_of_mem _ he, h1, h2⟩
    · rename_i hne
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, List.isEmpty_eq_false_iff] at hne
      split
      · refine ⟨ih.1, fun o ho => ?_, ih.2.2⟩
        obtain ⟨a, b, c, d, e, he, h1, h2⟩ := ih.2.1 o ho
        exact ⟨a, b, c, d, e, List.mem_cons_of_mem _ he, h1, h2⟩
      · rename_i hseen
        simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hseen
        have hlab : String.ofList (cleanLabel l) ≠ "" := by
          intro h; have := congrArg String.toList h; simp at this; exact hne.1 this
        have hpr : String.ofList (strip p.toList) ≠ "" := by
          intro h; have := congrArg String.toList h; simp at this; exact hne.2 this
        have hhead : ((String.ofList (cleanLabel l), String.ofList (strip p.toList)) : FollowUp) =
            (String.ofList (cleanLabel l), String.ofList (strip p.toList)) := rfl
        split
        · refine ⟨by simp; omega, fun o ho => ?_, by simp⟩
          simp only [List.mem_singleton] at ho; subst ho
          exact ⟨hlab, hpr, by simpa using hseen.1, by simpa using hseen.2,
            (l, p), by simp, rfl, rfl⟩
        · rename_i hn3
          have ih' := pick_spec rest (lower (cleanLabel l) :: lower (strip p.toList) :: seen)
            (n + 1) (by omega)
          refine ⟨by simp; omega, fun o ho => ?_, ?_⟩
          · simp only [List.mem_cons] at ho
            rcases ho with rfl | ho
            · exact ⟨hlab, hpr, by simpa using hseen.1, by simpa using hseen.2,
                (l, p), by simp, rfl, rfl⟩
            · obtain ⟨a, b, c, d, e, he, h1, h2⟩ := ih'.2.1 o ho
              simp only [List.contains_cons, Bool.or_eq_false_iff] at c d
              exact ⟨a, b, c.2.2, d.2.2, e, List.mem_cons_of_mem _ he, h1, h2⟩
          · refine List.Pairwise.cons (fun o ho => ?_) ih'.2.2
            obtain ⟨_, _, c, d, _⟩ := ih'.2.1 o ho
            simp only [List.contains_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at c d
            simp only [String.toList_ofList]
            exact ⟨fun h => c.1 h.symm, fun h => d.2.1 h.symm, fun h => d.1 h.symm,
              fun h => c.2.1 h.symm⟩

/-- DR-063.c11: never more than three, no repeats (no label or request twice, case-folded),
no empty label or request. -/
@[dr_claim "DR-063.c11"]
theorem at_most_three_distinct_nonempty (t : TurnF) :
    (suggest t).length ≤ 3 ∧ (∀ o ∈ suggest t, o.1 ≠ "" ∧ o.2 ≠ "") ∧
    (suggest t).Pairwise (fun a b => lower a.1.toList ≠ lower b.1.toList ∧
      lower a.2.toList ≠ lower b.2.toList) := by
  have := pick_spec (afterAStop t ++ unmetRequirements t ++ afterChanges t ++ afterAnAnswer t)
    [] 0 (by decide)
  refine ⟨this.1, fun o ho => ⟨(this.2.1 o ho).1, (this.2.1 o ho).2.1⟩, ?_⟩
  exact this.2.2.imp (fun h => ⟨h.1, h.2.1⟩)

/-- DR-063.c12: the request is never rewritten: each suggestion's request is a rule's request
with only its surrounding whitespace removed (no record number is replaced in it), while its
label is the rule's label cleaned and shortened. -/
@[dr_claim "DR-063.c12"]
theorem request_never_rewritten (t : TurnF) :
    ∀ o ∈ suggest t, ∃ c ∈ afterAStop t ++ unmetRequirements t ++ afterChanges t ++
      afterAnAnswer t, o.2 = String.ofList (strip c.2.toList) ∧
        o.1 = String.ofList (cleanLabel c.1) := by
  intro o ho
  have := pick_spec (afterAStop t ++ unmetRequirements t ++ afterChanges t ++ afterAnAnswer t)
    [] 0 (by decide)
  obtain ⟨_, _, _, _, e⟩ := this.2.1 o ho
  exact e

theorem length_lstrip_le : ∀ (s : List Char), (lstrip s).length ≤ s.length
  | [] => by simp [lstrip]
  | a :: l => by
    unfold lstrip; simp only [List.dropWhile]
    split
    · have := length_lstrip_le l; unfold lstrip at this; simp; omega
    · simp

theorem lead_pos : lead.toList.length > 0 := by decide +kernel

theorem stripLead_done : ∀ (f : Nat) (s : List Char), s.length < f →
    lead.toList.isPrefixOf (stripLead f s) = false
  | 0, s, h => by omega
  | f + 1, s, h => by
    unfold stripLead
    by_cases hp : lead.toList.isPrefixOf s = true
    · simp only [hp, ↓reduceIte]
      apply stripLead_done f
      have h1 := length_lstrip_le (s.drop lead.length)
      have h2 : lead.toList.length ≤ s.length :=
        (List.isPrefixOf_iff_prefix.mp hp).length_le
      have h3 := lead_pos
      simp only [List.length_drop, String.length_toList] at h1 h2 h3 ⊢
      omega
    · simp only [hp, Bool.false_eq_true, ↓reduceIte]

/-- DR-063.c7: "carry on" restates the request once: what follows the preamble never starts
with the preamble again, however many times the run was carried on. -/
@[dr_claim "DR-063.c7"]
theorem carry_on_restates_once (t : TurnF) (hs : t.succeeded = false)
    (h : stoppedBy.contains t.stopReason = true) :
    ∃ r, afterAStop t = [("Carry on from where it stopped", carryOn ++ String.ofList r)] ∧
      lead.toList.isPrefixOf r = false := by
  have h' : t.stopReason ∈ stoppedBy := by simpa using h
  refine ⟨stripLead (t.prompt.length + 1) t.prompt.toList, by simp [afterAStop, hs, h'], ?_⟩
  exact stripLead_done _ _ (by simp [String.length_toList])

/-- DR-063.c8: the payload's `follow_ups` are worked out from the turn each time (the payload
calls `suggest_follow_ups(turn)`), and no stored record has the field. -/
def payloadFollowUpsFrom : String := "suggest_follow_ups"

@[dr_claim "DR-063.c8"]
theorem follow_ups_never_stored :
    payloadFollowUpsFrom = "suggest_follow_ups" ∧ "follow_ups" ∉ Store.storedTurnKeys ∧
    "follow_ups" ∉ Steps.turnKeys true := by decide +kernel

/-- What the terminal app sees. -/
inductive AppEvent where
  /-- `_turn` begins: `_suggesting = False`. -/
  | turnStarted
  /-- `_render_outcome(turn)` with a turn: `_suggesting = True`. -/
  | rendered
  /-- The run ended with no turn: `_render_outcome(None)` returns at once. -/
  | endedWithoutTurn
  deriving DecidableEq, Repr

def appStep (suggesting : Bool) : AppEvent → Bool
  | .turnStarted => false
  | .rendered => true
  | .endedWithoutTurn => suggesting

/-- `App.follow_ups` (what `/next` offers). -/
@[py_mirror "tui.app.App.follow_ups" "tui.commands._next"]
def appFollowUps (suggesting : Bool) (last : Option TurnF) : List FollowUp :=
  match last with
  | some t => if suggesting then suggest t else []
  | none => []

/-- DR-063.c10: after a run that ended with no turn, `/next` offers nothing, whatever the
history holds. -/
@[dr_claim "DR-063.c10"]
theorem next_after_no_turn_offers_nothing (evs : List AppEvent) (s : Bool) (last : Option TurnF) :
    appFollowUps ((evs ++ [AppEvent.turnStarted, AppEvent.endedWithoutTurn]).foldl appStep s)
      last = [] := by
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, appStep]
  cases last <;> rfl

end AutoSE.Session.FollowUps
