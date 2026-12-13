/-
Durable sessions (DR-026, DR-055's trace budget, DR-056's pruning):

* `_safe_id`, `new_session_id`, `FileSessionStore.save` / `_write_gitignore` / `resolve` /
  `_prune` / `delete`, `SessionRecord.from_dict`'s version check and `bounded`, and the field
  sets of `TurnRecord.to_dict` (`src/logic/persistence.py`);
* `Session.persist` / `_record` / `restore` (`src/logic/session.py`) and
  `SessionMemory.__init__` / `restore` / `record` (`src/logic/common/memory.py`).

Abstractions. A change's content is its byte size (what `bounded` decides on); a trace is its
size (`_trace_size`, an oracle) and its counts. Characters are ASCII for `_safe_id`: Python's
`str.isalnum` also accepts non-ASCII letters and digits, which can neither be `/` nor `.`.
File-system effects are explicit steps; mtimes are numbers.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude
import AutoSEModel.Outcome
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.Session.Store

/-! ### Ids and file names -/

/-- `character.isalnum() or character in "-_"`: Python's `str.isalnum` is Unicode (letters and
digits of every script), as `Py.Str.isalnum` is. -/
def safeChar (c : Char) : Bool :=
  Py.Str.inRanges Py.Unicode.alphaRanges c || Py.Str.inRanges Py.Unicode.decimalRanges c ||
    Py.Str.inRanges Py.Unicode.digitRanges c || Py.Str.inRanges Py.Unicode.numericRanges c ||
    c == '-' || c == '_'

/-- `_safe_id`. -/
@[py_mirror "logic.persistence._safe_id"]
def safeId (s : String) : String :=
  if (s.toList.filter safeChar).isEmpty then "unnamed" else String.ofList (s.toList.filter safeChar)

theorem safeId_chars (s : String) : ∀ c ∈ (safeId s).toList, safeChar c = true := by
  intro c hc
  unfold safeId at hc
  split at hc
  · revert c; decide +kernel
  · rw [String.toList_ofList] at hc; exact (List.mem_filter.mp hc).2

/-- DR-026.c5: what `_path` puts before `.json` is one non-empty path component made of
alphanumerics, `-` and `_`: no `/`, no `.`, so not `.` or `..` either. Nothing derived from an
id can name a file outside the sessions directory. -/
@[dr_claim "DR-026.c5"]
theorem safe_id_cannot_escape (s : String) :
    '/' ∉ (safeId s).toList ∧ '.' ∉ (safeId s).toList ∧ '\\' ∉ (safeId s).toList ∧
    (safeId s).toList ≠ [] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := safeId_chars s _ h; revert this; decide +kernel
  · have := safeId_chars s _ h; revert this; decide +kernel
  · have := safeId_chars s _ h; revert this; decide +kernel
  · unfold safeId; split
    · decide
    · rename_i h; rw [String.toList_ofList]; simpa using h

/-- `%02d`. -/
def pad2 (n : Nat) : List Char := [Char.ofNat (48 + n / 10 % 10), Char.ofNat (48 + n % 10)]

/-- `HHMMSS` for a time of day in seconds. -/
def hms (secs : Nat) : List Char := pad2 (secs / 3600) ++ pad2 (secs / 60 % 60) ++ pad2 (secs % 60)

/-- `new_session_id` on a date (`%Y%m%d`) and a time of day in seconds, both from the clock it
reads: `time.gmtime()` (UTC) since #52, `time.localtime()` before. -/
@[py_mirror "logic.persistence.new_session_id"]
def newSessionId (date : String) (secs : Nat) (suffix : String) : String :=
  date ++ "-" ++ String.ofList (hms secs) ++ "-" ++ suffix

/-- `time.localtime()` in `America/New_York` on 2026-11-01, for `u` seconds after 00:00 UTC
that day (between 04:00 and 29:00 UTC, all on the local date 20261101): daylight time
(UTC-4) until 06:00 UTC, standard time (UTC-5) after. -/
def nyLocalSecs (u : Nat) : Nat := if u < 6 * 3600 then u - 4 * 3600 else u - 5 * 3600

/-- DR-026.c4 before #52, untagged: ids were stamped in *local* time, which runs backwards at
the end of daylight saving: a session started at 01:30 EDT sorted after one started 40 minutes
later at 01:10 EST. -/
theorem local_time_ids_not_chronological_before :
    let u1 := 5 * 3600 + 30 * 60      -- 05:30 UTC = 01:30 EDT
    let u2 := 6 * 3600 + 10 * 60      -- 06:10 UTC = 01:10 EST, forty minutes later
    u1 < u2 ∧
    newSessionId "20261101" (nyLocalSecs u2) "aaaaaa" <
      newSessionId "20261101" (nyLocalSecs u1) "aaaaaa" := by decide +kernel

/-- Lists of equal length, the first before the second, stay in that order whatever follows. -/
theorem lt_append_of_lt : ∀ {l₁ l₂ : List Char} (t₁ t₂ : List Char),
    l₁.length = l₂.length → l₁ < l₂ → l₁ ++ t₁ < l₂ ++ t₂
  | [], [], _, _, _, h => by cases h
  | [], _ :: _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, hl, _ => by simp at hl
  | a :: l₁, b :: l₂, t₁, t₂, hl, h => by
    cases h with
    | rel hab => exact List.Lex.rel hab
    | cons h => exact List.Lex.cons (lt_append_of_lt t₁ t₂ (by simpa using hl) h)

/-- A common prefix does not change the order. -/
theorem prefix_lt : ∀ (p : List Char) {a b : List Char}, a < b → p ++ a < p ++ b
  | [], _, _, h => h
  | _ :: p, _, _, h => List.Lex.cons (prefix_lt p h)

theorem pad2_length (n : Nat) : (pad2 n).length = 2 := rfl

theorem pad2_lt : ∀ a < 100, ∀ b < 100, a < b → pad2 a < pad2 b := by decide +kernel

theorem hms_lt (u₁ u₂ : Nat) (h : u₁ < u₂) (h₂ : u₂ < 86400) (t₁ t₂ : List Char) :
    hms u₁ ++ t₁ < hms u₂ ++ t₂ := by
  unfold hms
  simp only [List.append_assoc]
  rcases Nat.lt_or_ge (u₁ / 3600) (u₂ / 3600) with hh | hh
  · exact lt_append_of_lt _ _ rfl (pad2_lt _ (by omega) _ (by omega) hh)
  · have he : u₁ / 3600 = u₂ / 3600 := by omega
    rw [he]; apply prefix_lt
    rcases Nat.lt_or_ge (u₁ / 60 % 60) (u₂ / 60 % 60) with hm | hm
    · exact lt_append_of_lt _ _ rfl (pad2_lt _ (by omega) _ (by omega) hm)
    · have hm' : u₁ / 60 % 60 = u₂ / 60 % 60 := by omega
      rw [hm']; apply prefix_lt
      exact lt_append_of_lt _ _ rfl (pad2_lt _ (by omega) _ (by omega) (by omega))

theorem hms_length (u : Nat) : (hms u).length = 6 := rfl

/-- DR-026.c4: "Ids are `YYYYMMDD-HHMMSS-<random>`: time-ordered so a directory listing is
chronological". Stamped in UTC, which never runs backwards: on one date a later second gives a
later id, whatever the random suffixes; a later date (`%Y%m%d`, eight digits each) gives a later
id whatever the times; and the two instants the local stamp put out of order now sort in the
order they happened. -/
@[dr_claim "DR-026.c4"]
theorem utc_ids_chronological :
    (∀ (d s₁ s₂ : String) (u₁ u₂ : Nat), u₁ < u₂ → u₂ < 86400 →
      newSessionId d u₁ s₁ < newSessionId d u₂ s₂) ∧
    (∀ (d₁ d₂ s₁ s₂ : String) (u₁ u₂ : Nat), d₁.length = d₂.length → d₁ < d₂ →
      newSessionId d₁ u₁ s₁ < newSessionId d₂ u₂ s₂) ∧
    (let u1 := 5 * 3600 + 30 * 60
     let u2 := 6 * 3600 + 10 * 60
     newSessionId "20261101" u1 "bbbbbb" < newSessionId "20261101" u2 "aaaaaa") := by
  refine ⟨fun d s₁ s₂ u₁ u₂ h h₂ => ?_, fun d₁ d₂ s₁ s₂ u₁ u₂ hl h => ?_, by decide +kernel⟩
  · show List.lt _ _
    simp only [newSessionId, String.toList_append, String.toList_ofList, List.append_assoc]
    exact prefix_lt _ (prefix_lt _ (hms_lt u₁ u₂ h h₂ _ _))
  · show List.lt _ _
    simp only [newSessionId, String.toList_append, String.toList_ofList, List.append_assoc]
    exact lt_append_of_lt _ _ (by simpa [String.length] using hl) h

/-! ### Saving -/

/-- The session file and its temporary sibling, as a save leaves them. -/
structure Disk where
  target : Option String
  tmp : Option String
  deriving DecidableEq, Repr

/-- One step of `save`: write the temporary file (an interrupted write leaves any prefix),
then `os.replace` it onto the target. -/
inductive SaveStep where
  | writeTmp (written : String)
  | replace
  deriving DecidableEq, Repr

def SaveStep.run (d : Disk) : SaveStep → Disk
  | .writeTmp w => { d with tmp := some w }
  | .replace => { target := d.tmp, tmp := none }

/-- `FileSessionStore.save`: the full write, then the rename. -/
@[py_mirror "logic.persistence.FileSessionStore.save"]
def saveSteps (new : String) : List SaveStep := [.writeTmp new, .replace]

/-- DR-026.c3: whatever step a save is interrupted at — even part way through writing the
temporary file, which leaves any prefix of the new text there — the session file holds the
previous version or the new one, never a truncated one. -/
@[dr_claim "DR-026.c3"]
theorem interrupted_save_keeps_previous (old new part : String) (tmp0 : Option String)
    (k : Nat) :
    let done := ((saveSteps new).take k).foldl SaveStep.run ⟨some old, tmp0⟩
    let interrupted := if k = 0 then (SaveStep.writeTmp part).run done else done
    (done.target = some old ∨ done.target = some new) ∧
    (interrupted.target = some old ∨ interrupted.target = some new) := by
  rcases k with _ | _ | k <;> simp [saveSteps, SaveStep.run]

/-- `_write_gitignore`: leaves an existing one alone; otherwise writes `*` (best effort). -/
@[py_mirror "logic.persistence.FileSessionStore._write_gitignore"]
def writeGitignore (existing : Option String) (writeOk : Bool) : Option String :=
  match existing with
  | some s => some s
  | none => if writeOk then some "*\n" else none

/-- The order of `save`'s effects. -/
def saveOrder : List String := ["mkdir", "gitignore", "write_tmp", "replace", "prune"]

/-- DR-026.c6: on first write the directory gets a `.gitignore` holding `*`, and it is written
before the session file is (the order `save` runs them in). -/
@[dr_claim "DR-026.c6"]
theorem gitignore_on_first_write : writeGitignore none true = some "*\n" ∧
    saveOrder.idxOf "gitignore" < saveOrder.idxOf "write_tmp" := by decide +kernel

/-! ### Reading: the version check (DR-026.c7) -/

/-- A JSON value where `version` is read. -/
inductive JVal where
  | int (n : Int)
  /-- A JSON number with a fraction; `int()` truncates it. -/
  | float (truncated : Int)
  | str (s : String)
  | bool (b : Bool)
  | null
  | missing
  deriving DecidableEq, Repr

/-- `int(s)` for a string of ASCII digits with an optional sign; anything else raises. -/
def parseIntStr (s : String) : Option Int :=
  match s.toList with
  | '-' :: ds => if !ds.isEmpty && ds.all Char.isDigit then
      some (-(String.ofList ds).toNat!) else none
  | '+' :: ds | ds => if !ds.isEmpty && ds.all Char.isDigit then
      some (String.ofList ds).toNat! else none

/-- `_int`: `int(value)`, or 0 when that raises. -/
@[py_mirror "logic.persistence._int"]
def pyInt : JVal → Int
  | .int n => n
  | .float t => t
  | .str s => (parseIntStr s).getD 0
  | .bool b => if b then 1 else 0
  | .null | .missing => 0

/-- `_is_format`: exactly the integer 1 (`true` is not an integer here). -/
@[py_mirror "logic.persistence._is_format"]
def isFormat : JVal → Bool
  | .int 1 => true
  | _ => false

/-- `_version_refusal`: a newer AutoSE for an integer above 1, otherwise a version this build
does not understand. -/
@[py_mirror "logic.persistence._version_refusal"]
def versionRefusal : JVal → String
  | .int n => if n > 1 then "this session was written by a newer AutoSE"
    else "this session has a format version this build does not understand"
  | _ => "this session has a format version this build does not understand"

/-- `SessionRecord.from_dict`'s gate: `some why` is a `SessionStoreError` with its
explanation, `none` a record that is parsed. -/
@[py_mirror "logic.persistence.SessionRecord.from_dict"]
def refusal (v : JVal) (id : String) : Option String :=
  if !isFormat v then some (versionRefusal v)
  else if id == "" then some "stored session has no id"
  else none

/-- The gate before #53, untagged: `_int(version) > 1` was the only test. -/
def refusalBefore (v : JVal) (id : String) : Option String :=
  if pyInt v > 1 then some "this session was written by a newer AutoSE"
  else if id == "" then some "stored session has no id"
  else none

/-- What the newer AutoSE this check exists for writes is refused. -/
theorem newer_int_version_refused (n : Int) (h : n > 1) : (refusal (.int n) "x").isSome := by
  have : n ≠ 1 := by omega
  simp [refusal, isFormat, this]

/-- DR-026.c7: "A record naming a version this build does not understand is **refused with
an explanation** rather than parsed optimistically". Only a record whose `version` is the
integer 1 is parsed; any other value, or none, is refused, and a newer AutoSE's integer is
refused with "upgrade". -/
@[dr_claim "DR-026.c7"]
theorem only_format_one_parsed (v : JVal) (id : String) :
    ((refusal v id).isNone → v = .int 1) ∧
    (v ≠ .int 1 → refusal v id = some (versionRefusal v)) ∧
    (∀ n : Int, n > 1 → refusal (.int n) id = some "this session was written by a newer AutoSE") := by
  refine ⟨fun h => ?_, fun hv => ?_, fun n hn => ?_⟩
  · cases v with
    | int n =>
      by_cases h1 : n = 1
      · rw [h1]
      · simp [refusal, isFormat, h1] at h
    | _ => simp [refusal, isFormat] at h
  · have : isFormat v = false := by
      cases v with
      | int n => by_cases h1 : n = 1 <;> simp_all [isFormat]
      | _ => rfl
    simp [refusal, this]
  · have : n ≠ 1 := by omega
    simp [refusal, isFormat, versionRefusal, this, hn]

/-- DR-026.c7 before #53, untagged: only versions above 1 were refused: a record saying
`"version": "2.0"`, `0`, `-3`, `null`, or nothing at all read as version 0 and was parsed as a
version-1 record. -/
theorem odd_versions_parsed_optimistically_before :
    refusalBefore (.str "2.0") "x" = none ∧ refusalBefore (.int 0) "x" = none ∧
    refusalBefore (.int (-3)) "x" = none ∧ refusalBefore .missing "x" = none := by
  decide +kernel

/-! ### What is stored (DR-026.c8): fact tables checked against the source -/

/-- The keys `TurnRecord.to_dict` writes (`trace` only when there is one). -/
@[py_mirror "logic.persistence.TurnRecord.to_dict"]
def storedTurnKeys : List String :=
  ["prompt", "answer", "tier", "stop_reason", "prompt_tokens", "completion_tokens",
   "files_changed", "changes", "undone", "requirements", "route", "trace"]

/-- `str(document.get("answer", ""))` in `TurnRecord.from_dict`, on the JSON values a stored
answer can hold. Not modelled: a float (`JVal.float` keeps only its integer part, and Python's
`str` of a float is its shortest decimal form) and a JSON list or object (Python's `str` gives
`"[1]"`; `JVal` has no such value). No AutoSE code writes either, and the differential test draws
neither. -/
@[py_mirror "logic.persistence.TurnRecord.from_dict"]
def answerOf : JVal → String
  | .missing => ""
  | .null => "None"
  | .bool b => if b then "True" else "False"
  | .str s => s
  | .int n => toString n
  | .float t => toString t

/-- A turn's answer as a session shows it after it was stored and opened again, by whichever
Adapter: `Session.snapshot` (which `persist` saves) copies `Turn.answer` into the `TurnRecord`, `to_dict` writes it as a
JSON string (`"answer": self.answer`), `from_dict` reads it back (`answerOf`), `Session.restore`
copies it into the `Turn`, and `turn_payload` shows it. No step reads which Adapter wrote it or
which one reads it. -/
@[py_mirror "logic.persistence.TurnRecord.to_dict" "logic.session.Session.snapshot"
  "logic.session.Session.restore"
  "gui.payloads.turn_payload"]
def reopenedAnswer (answer : String) : String := answerOf (.str answer)

theorem reopened_answer (answer : String) : reopenedAnswer answer = answer := rfl

/-- `_ROUTE_KEYS`: what a stored route step keeps. -/
def routeKeys : List String := ["kind", "stage", "title", "unmet"]

/-- DR-026.c8: never a raw tool transcript, never an intermediate stage artifact: a stored turn
has no `artifacts`, `messages` or `transcript`, and a stored route step drops the validator's
`detail` (its feedback). The bounded step trace is DR-055's refinement, checked there. -/
@[dr_claim "DR-026.c8"]
theorem no_transcript_or_artifact_stored :
    "artifacts" ∉ storedTurnKeys ∧ "messages" ∉ storedTurnKeys ∧
    "transcript" ∉ storedTurnKeys ∧ "detail" ∉ routeKeys ∧ "feedback" ∉ routeKeys := by
  decide +kernel

/-! ### `persist` and `_record` (DR-026.c1, c9) -/

/-- What `self._store.save(self.snapshot())` did: returned, or raised anything at all. -/
inductive SaveResult where
  | ok
  | raised (message : String)
  deriving DecidableEq, Repr

/-- `Session.persist`: never raises; a failure becomes a `session_save_failed` event. -/
@[py_mirror "logic.session.Session.persist"]
def persist : SaveResult → Option String
  | .ok => none
  | .raised m => some m

/-- DR-026.c9: whatever the save raises, `persist` returns, emitting `session_save_failed`
with the error. -/
@[dr_claim "DR-026.c9"]
theorem persist_catches_everything (m : String) :
    persist (.raised m) = some m ∧ persist .ok = none := ⟨rfl, rfl⟩

/-- `Session._run` then `_record`: `(turn recorded, session saved)`. -/
@[py_mirror "logic.session.Session._record"]
def finishTurn : AutoSE.Outcome.RunEnd → Bool × Bool
  | .outcome _ | .inferenceError | .otherError => (true, true)
  | .aborted => (false, false)

/-- DR-026.c1: every turn that is recorded is written to disk straight after (`_record` ends
with `persist()`). Since #9 a run that raises an `Exception` is recorded too, so it is saved
as well; a run aborted in the run itself records nothing. An abort that lands in the history
summary `_record` asks for comes after the turn is recorded, and since #129 `_record` saves in a
`finally` (`AgentLoop.promoteInterrupted`, `summary_abort_keeps_turn`). -/
@[dr_claim "DR-026.c1"]
theorem every_turn_saved (e : AutoSE.Outcome.RunEnd) :
    (finishTurn e).1 = true → (finishTurn e).2 = true := by
  cases e <;> simp [finishTurn]

/-- DR-024 (amended for #129): "A second ctrl-c can also land after the run is recorded, most
often in the history summary that recording it asks for (DR-004). The turn is then kept, with its
changes, and saved, and the TUI says that `/undo` can revert it rather than that the turn was not
recorded." For a completed turn whose summary request is interrupted (a session at its verbatim
bound, with a summariser and a summary allowed), the interrupt escapes `_record` after the turn was recorded
and saved, so the line `App._turn` prints (`abort_note` of whether the history grew) is the
"kept" one. A second ctrl-c in the run itself records no turn and gets the "not recorded" line.
Before #129 the same input escaped unsaved, under the "not recorded" line. -/
@[dr_claim "DR-024.c17"]
theorem summary_abort_keeps_turn (cfg : AutoSE.AgentLoop.SessionCfg) (k : Nat)
    (t : AutoSE.AgentLoop.Turn) (s : AutoSE.AgentLoop.Session) (hc : cfg.compress = true)
    (hz : cfg.maxSummary ≠ some 0) (hk : cfg.maxVerbatim = some k) (hl : s.exchanges.length = k)
    (ht : t.succeeded = true) :
    let r := AutoSE.AgentLoop.promoteInterrupted cfg t s
    r.interrupted = true ∧ r.recorded = true ∧ r.saved = true ∧
    AutoSE.Outcome.abortNote r.recorded =
      "  aborted — this turn was kept, so /undo can revert what it changed" ∧
    AutoSE.Outcome.recordsTurn .aborted = false ∧
    AutoSE.Outcome.abortNote (AutoSE.Outcome.recordsTurn .aborted) =
      "  aborted — this turn was not recorded, so /undo cannot reach anything it changed" := by
  have h := AutoSE.AgentLoop.interrupted_compression_logged cfg k t s hc hz hk hl ht
  refine ⟨h.1, ?_, ?_, ?_, rfl, rfl⟩ <;> simp [AutoSE.AgentLoop.promoteInterrupted, ht,
    AutoSE.Outcome.abortNote]

/-- Before the fix (#129), untagged: the same kind of input escaped `_record` before `persist()`,
and the terminal said the turn was not recorded although it was in `_turns`. -/
theorem summary_abort_unsaved_before :
    let r := AutoSE.AgentLoop.promoteInterruptedBefore { maxVerbatim := some 1 }
      ⟨"second", "2", true, [], []⟩ { exchanges := [("first", "1")] }
    r.interrupted = true ∧ r.recorded = true ∧ r.saved = false := by
  decide +kernel

/-! ### `bounded`: the caps on stored content (DR-026.c11, c12; DR-055.c6) -/

/-- A side's fingerprint (`fingerprint`), as far as `FileChange.kind` reads it: `""` (not
known), `ABSENT`, or the size and SHA-256 of a file that was there. -/
inductive SPrint where
  | unknown
  | absent
  | present
  deriving DecidableEq, Repr

structure SChange where
  path : String
  /-- `len(before or b"") + len(after or b"")`. -/
  size : Nat
  restorable : Bool := true
  reason : String := ""
  /-- `before is not None` and `after is not None`. -/
  hasBefore : Bool := true
  hasAfter : Bool := true
  /-- `before_print` and `after_print` (#101). -/
  beforePrint : SPrint := .unknown
  afterPrint : SPrint := .unknown
  deriving DecidableEq, Repr

/-- `_existed`: the content is there, or a fingerprint says the file was. -/
def sExisted (has : Bool) (p : SPrint) : Bool := has || p == .present

/-- `FileChange.kind`: from the halves, or, where a half is not held, from its fingerprint. -/
@[py_mirror "logic.common.changes.FileChange.kind" "logic.common.changes._existed"]
def SChange.kind (c : SChange) : String :=
  if !sExisted c.hasBefore c.beforePrint then "created"
  else if !sExisted c.hasAfter c.afterPrint then "deleted" else "modified"

/-- `FileChange.kind` before #101, untagged: from which halves of the content are there. -/
def SChange.kindBefore (c : SChange) : String :=
  if !c.hasBefore then "created" else if !c.hasAfter then "deleted" else "modified"

/-- `_side_print(content, print, restorable)`: what `without_content` keeps of a side. -/
def sKept (p : SPrint) (has restorable : Bool) : SPrint :=
  if has then .present else if p != .unknown then p else if restorable then .absent else .unknown

structure STrace where
  /-- `_trace_size(trace)`. -/
  size : Nat
  stageTimes : Nat
  steps : Nat
  rounds : Nat
  ledger : Nat
  droppedSteps : Nat := 0
  droppedRounds : Nat := 0
  deriving DecidableEq, Repr

def STrace.hasSteps (t : STrace) : Bool := t.steps > 0 || t.rounds > 0

/-- `RunTrace.without_detail`. -/
@[py_mirror "logic.common.trace.RunTrace.without_detail"]
def STrace.withoutDetail (t : STrace) : STrace :=
  { t with steps := 0, rounds := 0, ledger := 0, droppedSteps := t.droppedSteps + t.steps,
           droppedRounds := t.droppedRounds + t.rounds }

structure STurn where
  changes : List SChange := []
  undone : List SChange := []
  trace : Option STrace := none
  deriving DecidableEq, Repr

def storedTooLarge : String := "its contents were too large to store with the session"

/-- `FileChange.without_content`: the content goes, each side's fingerprint stays (#101). -/
@[py_mirror "logic.common.changes.FileChange.without_content"]
def trimChange (c : SChange) : SChange :=
  { c with size := 0, restorable := false, hasBefore := false, hasAfter := false,
           reason := if c.reason == "" then storedTooLarge else c.reason,
           beforePrint := sKept c.beforePrint c.hasBefore c.restorable,
           afterPrint := sKept c.afterPrint c.hasAfter c.restorable }

/-- `_bound_changes`: one list of changes under the per-file cap and what is left of the
session budget. -/
@[py_mirror "logic.persistence._bound_changes"]
def boundChanges (maxC : Nat) : List SChange → Nat → List SChange × Nat
  | [], b => ([], b)
  | c :: cs, b =>
    if !c.restorable || c.size > maxC || c.size > b then
      let r := boundChanges maxC cs b
      (trimChange c :: r.1, r.2)
    else
      let r := boundChanges maxC cs (b - c.size)
      (c :: r.1, r.2)

def boundTrace (t : Option STrace) (tb : Nat) : Option STrace × Nat :=
  match t with
  | some tr => if tr.hasSteps then
      (if tr.size > tb then (some tr.withoutDetail, tb) else (some tr, tb - tr.size))
    else (some tr, tb)
  | none => (none, tb)

/-- One turn's `changes` and trace under the remaining budgets (`undone` waits for the second
pass). -/
def boundTurn (maxC : Nat) (t : STurn) (b tb : Nat) : STurn × Nat × Nat :=
  let cs := boundChanges maxC t.changes b
  let tr := boundTrace t.trace tb
  ({ t with changes := cs.1, trace := tr.1 }, cs.2, tr.2)

/-- The turns, newest first, each spending what the newer ones left. -/
def boundRev (maxC : Nat) : List STurn → Nat → Nat → List STurn
  | [], _, _ => []
  | t :: ts, b, tb =>
    let r := boundTurn maxC t b tb
    r.1 :: boundRev maxC ts r.2.1 r.2.2

/-- Budget left after the newest-first pass over `ts`. -/
def spent (maxC : Nat) : List STurn → Nat → Nat → Nat × Nat
  | [], b, tb => (b, tb)
  | t :: ts, b, tb => let r := boundTurn maxC t b tb; spent maxC ts r.2.1 r.2.2

/-- The second pass (#54): each turn's `undone`, newest first, from what the changes left. -/
def boundUndone (maxC : Nat) : List STurn → Nat → List STurn
  | [], _ => []
  | t :: ts, b =>
    let r := boundChanges maxC t.undone b
    { t with undone := r.1 } :: boundUndone maxC ts r.2

/-- `SessionRecord.bounded`: every turn's `changes` and trace newest first, then every turn's
`undone` newest first, from the session budget the changes left. -/
@[py_mirror "logic.persistence.SessionRecord.bounded"]
def bounded (maxC maxS maxT : Nat) (turns : List STurn) : List STurn :=
  (boundUndone maxC (boundRev maxC turns.reverse maxS maxT)
    (spent maxC turns.reverse maxS maxT).1).reverse

def defaultMaxChange : Nat := 256 * 1024
def defaultMaxSession : Nat := 8 * 1024 * 1024
def defaultMaxTrace : Nat := 2 * 1024 * 1024

theorem boundRev_append (maxC : Nat) : ∀ (xs ys : List STurn) (b tb : Nat),
    boundRev maxC (xs ++ ys) b tb =
      boundRev maxC xs b tb ++ boundRev maxC ys (spent maxC xs b tb).1 (spent maxC xs b tb).2
  | [], _, _, _ => rfl
  | x :: xs, ys, b, tb => by
    simp only [List.cons_append, boundRev, spent]
    rw [boundRev_append maxC xs ys]

theorem length_boundRev (maxC : Nat) : ∀ (xs : List STurn) (b tb : Nat),
    (boundRev maxC xs b tb).length = xs.length
  | [], _, _ => rfl
  | _ :: xs, _, _ => by simp [boundRev, length_boundRev maxC xs]

/-- What the first pass decides: a turn's `changes` and its trace. -/
def STurn.kept (t : STurn) : List SChange × Option STrace := (t.changes, t.trace)

/-- The second pass leaves the first pass's decisions alone. -/
theorem boundUndone_kept (maxC : Nat) : ∀ (ts : List STurn) (b : Nat),
    (boundUndone maxC ts b).map STurn.kept = ts.map STurn.kept
  | [], _ => rfl
  | t :: ts, b => by
    simp only [boundUndone, List.map_cons, boundUndone_kept maxC ts]
    rfl

theorem bounded_kept (maxC maxS maxT : Nat) (turns : List STurn) :
    (bounded maxC maxS maxT turns).map STurn.kept =
      (boundRev maxC turns.reverse maxS maxT).reverse.map STurn.kept := by
  simp only [bounded, List.map_reverse, boundUndone_kept]

/-- DR-026.c12 (and DR-055.c6's "newest turn first"): both budgets are spent newest-turn-first.
However long the older history, the newest turns keep exactly the changes and traces they would
keep alone. (What was undone is charged after every turn's changes: DR-026.c16.) -/
@[dr_claim "DR-026.c12"]
theorem newest_first (maxC maxS maxT : Nat) (older newer : List STurn) :
    ((bounded maxC maxS maxT (older ++ newer)).drop older.length).map STurn.kept =
      (bounded maxC maxS maxT newer).map STurn.kept := by
  rw [List.map_drop, bounded_kept, bounded_kept, ← List.map_drop]
  congr 1
  simp only [List.reverse_append]
  rw [boundRev_append, List.reverse_append]
  have : (boundRev maxC older.reverse (spent maxC newer.reverse maxS maxT).1
      (spent maxC newer.reverse maxS maxT).2).reverse.length = older.length := by
    simp [length_boundRev]
  rw [List.drop_left' this]

/-! #### DR-026.c11: both caps hold for everything stored, `undone` included (#54) -/

/-- A stored change is the change as it was, or the same change without its content. -/
def SChange.from (d c : SChange) : Prop := d = c ∨ d = trimChange c

theorem boundChanges_paths (maxC : Nat) : ∀ (cs : List SChange) (b : Nat),
    (boundChanges maxC cs b).1.map SChange.path = cs.map SChange.path
  | [], _ => rfl
  | c :: cs, b => by
    simp only [boundChanges]
    split <;> simp [boundChanges_paths maxC cs, trimChange]

theorem boundChanges_from (maxC : Nat) : ∀ (cs : List SChange) (b : Nat),
    ∀ d ∈ (boundChanges maxC cs b).1, ∃ c ∈ cs, SChange.from d c
  | [], _ => by simp [boundChanges]
  | c :: cs, b => by
    simp only [boundChanges]
    split
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨c, by simp, Or.inr rfl⟩
      · obtain ⟨c', hc', h⟩ := boundChanges_from maxC cs b d hd
        exact ⟨c', by simp [hc'], h⟩
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · exact ⟨d, by simp, Or.inl rfl⟩
      · obtain ⟨c', hc', h⟩ := boundChanges_from maxC cs _ d hd
        exact ⟨c', by simp [hc'], h⟩

theorem boundChanges_size (maxC : Nat) : ∀ (cs : List SChange) (b : Nat),
    ∀ d ∈ (boundChanges maxC cs b).1, d.size ≤ maxC
  | [], _ => by simp [boundChanges]
  | c :: cs, b => by
    simp only [boundChanges]
    split
    · intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · simp [trimChange]
      · exact boundChanges_size maxC cs b d hd
    · rename_i h
      intro d hd
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · simp at h
        omega
      · exact boundChanges_size maxC cs _ d hd

def sizes (cs : List SChange) : Nat := (cs.map SChange.size).sum

theorem boundChanges_spend (maxC : Nat) : ∀ (cs : List SChange) (b : Nat),
    sizes (boundChanges maxC cs b).1 + (boundChanges maxC cs b).2 = b
  | [], _ => by simp [boundChanges, sizes]
  | c :: cs, b => by
    simp only [boundChanges]
    split
    · have := boundChanges_spend maxC cs b
      simp only [sizes, List.map_cons, List.sum_cons] at this ⊢
      simp only [trimChange]
      omega
    · rename_i h
      simp at h
      have := boundChanges_spend maxC cs (b - c.size)
      simp only [sizes, List.map_cons, List.sum_cons] at this ⊢
      omega

/-- Paths and places: `changes` and `undone` keep every path, in order. -/
def STurn.paths (t : STurn) : List String × List String :=
  (t.changes.map SChange.path, t.undone.map SChange.path)

theorem boundRev_paths (maxC : Nat) : ∀ (ts : List STurn) (b tb : Nat),
    (boundRev maxC ts b tb).map STurn.paths = ts.map STurn.paths
  | [], _, _ => rfl
  | t :: ts, b, tb => by
    simp only [boundRev, List.map_cons, boundRev_paths maxC ts]
    simp [boundTurn, STurn.paths, boundChanges_paths]

theorem boundUndone_paths (maxC : Nat) : ∀ (ts : List STurn) (b : Nat),
    (boundUndone maxC ts b).map STurn.paths = ts.map STurn.paths
  | [], _ => rfl
  | t :: ts, b => by
    simp only [boundUndone, List.map_cons, boundUndone_paths maxC ts]
    simp [STurn.paths, boundChanges_paths]

/-- Every turn the first pass stores: `undone` untouched, `changes` from the input. -/
theorem boundRev_mem (maxC : Nat) : ∀ (ts : List STurn) (b tb : Nat),
    ∀ o ∈ boundRev maxC ts b tb, ∃ t ∈ ts, o.undone = t.undone ∧
      (∀ d ∈ o.changes, ∃ c ∈ t.changes, SChange.from d c) ∧ ∀ d ∈ o.changes, d.size ≤ maxC
  | [], _, _ => by simp [boundRev]
  | t :: ts, b, tb => by
    intro o ho
    simp only [boundRev, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨t, by simp, rfl, boundChanges_from maxC _ _, boundChanges_size maxC _ _⟩
    · obtain ⟨t', ht', h⟩ := boundRev_mem maxC ts _ _ o ho
      exact ⟨t', by simp [ht'], h⟩

theorem boundUndone_mem (maxC : Nat) : ∀ (ts : List STurn) (b : Nat),
    ∀ o ∈ boundUndone maxC ts b, ∃ t ∈ ts, o.changes = t.changes ∧
      (∀ d ∈ o.undone, ∃ c ∈ t.undone, SChange.from d c) ∧ ∀ d ∈ o.undone, d.size ≤ maxC
  | [], _ => by simp [boundUndone]
  | t :: ts, b => by
    intro o ho
    simp only [boundUndone, List.mem_cons] at ho
    rcases ho with rfl | ho
    · exact ⟨t, by simp, rfl, boundChanges_from maxC _ _, boundChanges_size maxC _ _⟩
    · obtain ⟨t', ht', h⟩ := boundUndone_mem maxC ts _ o ho
      exact ⟨t', by simp [ht'], h⟩

theorem boundRev_spend (maxC : Nat) : ∀ (ts : List STurn) (b tb : Nat),
    ((boundRev maxC ts b tb).map fun o => sizes o.changes).sum + (spent maxC ts b tb).1 = b
  | [], _, _ => by simp [boundRev, spent]
  | t :: ts, b, tb => by
    have := boundRev_spend maxC ts (boundTurn maxC t b tb).2.1 (boundTurn maxC t b tb).2.2
    have h2 := boundChanges_spend maxC t.changes b
    simp only [boundRev, spent, List.map_cons, List.sum_cons]
    simp only [boundTurn] at this ⊢
    omega

theorem boundUndone_spend (maxC : Nat) : ∀ (ts : List STurn) (b : Nat),
    ((boundUndone maxC ts b).map fun o => sizes o.undone).sum ≤ b
  | [], _ => by simp [boundUndone]
  | t :: ts, b => by
    have := boundUndone_spend maxC ts (boundChanges maxC t.undone b).2
    have h2 := boundChanges_spend maxC t.undone b
    simp only [boundUndone, List.map_cons, List.sum_cons]
    omega

theorem boundUndone_changes (maxC : Nat) : ∀ (ts : List STurn) (b : Nat),
    (boundUndone maxC ts b).map (fun o => sizes o.changes) = ts.map (fun t => sizes t.changes)
  | [], _ => rfl
  | t :: ts, b => by simp [boundUndone, boundUndone_changes maxC ts]

/-- What a stored turn holds in change content, `changes` and `undone` together. -/
def STurn.stored (t : STurn) : Nat := sizes t.changes + sizes t.undone

theorem sum_add_map {α : Type} (f g : α → Nat) : ∀ (l : List α),
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum
  | [] => rfl
  | x :: xs => by simp [sum_add_map f g xs]; omega

/-- DR-026.c11: "256 KiB per file, 8 MiB per session." For any history, every stored change,
in `changes` and in `undone` alike, is a change of the input with its content kept or dropped
(`trimChange`: unrestorable, with a reason); every path keeps its place; no stored change holds
more than the per-file cap; and all of them together hold no more than the session cap. -/
@[dr_claim "DR-026.c11"]
theorem stored_content_capped (maxC maxS maxT : Nat) (turns : List STurn) :
    let out := bounded maxC maxS maxT turns
    out.map STurn.paths = turns.map STurn.paths ∧
    (∀ o ∈ out, ∀ d ∈ o.changes ++ o.undone, d.size ≤ maxC ∧
      ∃ t ∈ turns, ∃ c ∈ t.changes ++ t.undone, SChange.from d c) ∧
    (out.map STurn.stored).sum ≤ maxS := by
  intro out
  refine ⟨?_, ?_, ?_⟩
  · simp only [out, bounded, List.map_reverse, boundUndone_paths, boundRev_paths,
      List.reverse_reverse]
  · intro o ho d hd
    simp only [out, bounded, List.mem_reverse] at ho
    obtain ⟨p, hp, hpc, hu, hus⟩ := boundUndone_mem maxC _ _ o ho
    obtain ⟨t, ht, htu, hc, hcs⟩ := boundRev_mem maxC _ _ _ p hp
    have ht' : t ∈ turns := List.mem_reverse.mp ht
    simp only [List.mem_append] at hd
    rcases hd with hd | hd
    · rw [hpc] at hd
      obtain ⟨c, hcm, hf⟩ := hc d hd
      exact ⟨hcs d hd, t, ht', c, by simp [hcm], hf⟩
    · obtain ⟨c, hcm, hf⟩ := hu d hd
      rw [htu] at hcm
      exact ⟨hus d hd, t, ht', c, by simp [hcm], hf⟩
  · have h1 := boundRev_spend maxC turns.reverse maxS maxT
    have h2 := boundUndone_spend maxC (boundRev maxC turns.reverse maxS maxT)
      (spent maxC turns.reverse maxS maxT).1
    have h3 := boundUndone_changes maxC (boundRev maxC turns.reverse maxS maxT)
      (spent maxC turns.reverse maxS maxT).1
    have hs : STurn.stored = fun o => sizes o.changes + sizes o.undone := rfl
    simp only [out, bounded, List.map_reverse, List.sum_reverse, hs, sum_add_map, h3]
    omega

theorem boundTurn_congr (maxC : Nat) (t t' : STurn) (h : t.kept = t'.kept) (b tb : Nat) :
    (boundTurn maxC t b tb).1.kept = (boundTurn maxC t' b tb).1.kept ∧
    (boundTurn maxC t b tb).2 = (boundTurn maxC t' b tb).2 := by
  simp only [STurn.kept, Prod.mk.injEq] at h
  simp [boundTurn, STurn.kept, h.1, h.2]

theorem boundRev_congr (maxC : Nat) : ∀ (ts ts' : List STurn), ts.map STurn.kept = ts'.map STurn.kept →
    ∀ b tb, (boundRev maxC ts b tb).map STurn.kept = (boundRev maxC ts' b tb).map STurn.kept ∧
      spent maxC ts b tb = spent maxC ts' b tb
  | [], [], _, _, _ => ⟨rfl, rfl⟩
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | t :: ts, t' :: ts', h, b, tb => by
    simp only [List.map_cons, List.cons.injEq] at h
    have ht := boundTurn_congr maxC t t' h.1 b tb
    have ih := boundRev_congr maxC ts ts' h.2 (boundTurn maxC t b tb).2.1 (boundTurn maxC t b tb).2.2
    simp only [boundRev, spent, List.map_cons, ht.1, ht.2] at ih ⊢
    exact ⟨by rw [ih.1], ih.2⟩

theorem boundUndone_take (maxC : Nat) : ∀ (xs ys : List STurn) (b : Nat),
    (boundUndone maxC (xs ++ ys) b).take xs.length = boundUndone maxC xs b
  | [], _, _ => by simp [boundUndone]
  | x :: xs, ys, b => by
    simp only [List.cons_append, boundUndone, List.length_cons, List.take_succ_cons,
      boundUndone_take maxC xs ys]

/-- DR-026.c16: what an undo put back is charged after every turn's changes, newest turn first,
so it never costs a change that can still be undone its content. Every stored `undone` entry is an
undone change of the input with its content kept or dropped (`trimChange`), none is larger than
the per-file cap, and all stored content together is within the session cap. `bounded` is the
second pass, over the first pass's turns newest first, from the budget the changes left; that
pass gives the newest turns what they would get alone; and two histories with the same changes
and traces, whatever their `undone` lists hold, store the same changes and traces. -/
@[dr_claim "DR-026.c16"]
theorem undone_charged_last (maxC maxS maxT : Nat) (turns turns' : List STurn)
    (h : turns.map STurn.kept = turns'.map STurn.kept) :
    (∀ o ∈ bounded maxC maxS maxT turns, ∀ d ∈ o.undone, d.size ≤ maxC ∧
      ∃ t ∈ turns, ∃ c ∈ t.undone, SChange.from d c) ∧
    ((bounded maxC maxS maxT turns).map STurn.stored).sum ≤ maxS ∧
    bounded maxC maxS maxT turns = (boundUndone maxC (boundRev maxC turns.reverse maxS maxT)
      (spent maxC turns.reverse maxS maxT).1).reverse ∧
    (∀ xs ys b, (boundUndone maxC (xs ++ ys) b).take xs.length = boundUndone maxC xs b) ∧
    (bounded maxC maxS maxT turns).map STurn.kept =
      (bounded maxC maxS maxT turns').map STurn.kept := by
  refine ⟨?_, (stored_content_capped maxC maxS maxT turns).2.2, rfl, boundUndone_take maxC, ?_⟩
  · intro o ho d hd
    simp only [bounded, List.mem_reverse] at ho
    obtain ⟨p, hp, _, hu, hus⟩ := boundUndone_mem maxC _ _ o ho
    obtain ⟨t, ht, htu, _, _⟩ := boundRev_mem maxC _ _ _ p hp
    obtain ⟨c, hcm, hf⟩ := hu d hd
    rw [htu] at hcm
    exact ⟨hus d hd, t, List.mem_reverse.mp ht, c, hcm, hf⟩
  rw [bounded_kept, bounded_kept, List.map_reverse, List.map_reverse]
  congr 1
  exact (boundRev_congr maxC _ _ (by simp [List.map_reverse, h]) maxS maxT).1

/-- The #54 witness, now capped: a 9 MiB change an undo put back keeps its path and loses its
content, marked unrestorable with the reason. -/
theorem undone_content_now_capped :
    let big : SChange := ⟨"bundle.js", 9 * 1024 * 1024, true, "", true, false, .unknown, .unknown⟩
    let out := bounded defaultMaxChange defaultMaxSession defaultMaxTrace [{ undone := [big] }]
    out = [{ undone := [⟨"bundle.js", 0, false, storedTooLarge, false, false, .present,
      .absent⟩] }] := by
  decide +kernel

/-- The #101 witness before the fix, untagged: dropping the content dropped both halves, and
`FileChange.kind` read the kind from which halves were there, so an edited file whose content
was dropped came back as created (the dashboard's "new"). -/
theorem dropped_content_reads_as_created_before :
    let edited : SChange := { path := "bundle.js", size := 300000 }
    let out := bounded defaultMaxChange defaultMaxSession defaultMaxTrace [{ changes := [edited] }]
    edited.kind = "modified" ∧ out.map (·.changes.map SChange.kindBefore) = [["created"]] := by
  decide +kernel

/-- Dropping a change's content keeps its kind, whatever it held. -/
theorem trimChange_kind (c : SChange) : (trimChange c).kind = c.kind := by
  rcases c with ⟨_, _, r, _, hb, ha, bp, ap⟩
  cases r <;> cases hb <;> cases ha <;> cases bp <;> cases ap <;> rfl

theorem boundChanges_kinds (maxC : Nat) : ∀ (cs : List SChange) (b : Nat),
    (boundChanges maxC cs b).1.map SChange.kind = cs.map SChange.kind
  | [], _ => rfl
  | c :: cs, b => by
    simp only [boundChanges]
    split <;> simp [boundChanges_kinds maxC cs, trimChange_kind]

/-- DR-026.c17: "A change past a cap keeps its path and its place in the history and loses its
content, marked unrestorable with the reason — so a resumed session says "this file changed, and
I can no longer put it back" rather than either lying about it". Under either cap, each stored
change is the change at the same place with the same path and the same kind (#101), and one
whose content was dropped holds none, is unrestorable, and has a reason. -/
@[dr_claim "DR-026.c17"]
theorem dropped_content_keeps_kind (maxC : Nat) (cs : List SChange) (b : Nat) :
    (boundChanges maxC cs b).1.map SChange.path = cs.map SChange.path ∧
    (boundChanges maxC cs b).1.map SChange.kind = cs.map SChange.kind ∧
    ∀ d ∈ (boundChanges maxC cs b).1, ∃ c ∈ cs, d = c ∨
      (d = trimChange c ∧ d.size = 0 ∧ d.restorable = false ∧ d.reason ≠ "") := by
  refine ⟨boundChanges_paths maxC cs b, boundChanges_kinds maxC cs b, fun d hd => ?_⟩
  obtain ⟨c, hc, h⟩ := boundChanges_from maxC cs b d hd
  refine ⟨c, hc, ?_⟩
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · refine Or.inr ⟨rfl, rfl, rfl, ?_⟩
    simp only [trimChange]
    split <;> simp_all [storedTooLarge]

/-- The same witness now: the edited file stays edited, and a deleted one deleted. -/
theorem dropped_content_now_keeps_kind :
    let edited : SChange := { path := "bundle.js", size := 300000 }
    let removed : SChange := { path := "old.js", size := 300000, hasAfter := false }
    let out := bounded defaultMaxChange defaultMaxSession defaultMaxTrace
      [{ changes := [edited, removed] }]
    out.map (·.changes.map SChange.kind) = [["modified", "deleted"]] := by
  decide +kernel

/-- DR-055.c6: an older turn past the trace budget keeps its stage times and counts what it no
longer holds; a trace that is kept whole is charged to the budget. -/
@[dr_claim "DR-055.c6"]
theorem trace_past_budget_keeps_counts (t : STrace) (tb : Nat) (h : t.hasSteps = true) :
    let (t', tb') := boundTrace (some t) tb
    (t' = some t ∧ t.size ≤ tb ∧ tb' = tb - t.size) ∨
    (t' = some t.withoutDetail ∧ t.size > tb ∧ tb' = tb ∧
      t.withoutDetail.stageTimes = t.stageTimes ∧
      t.withoutDetail.steps = 0 ∧ t.withoutDetail.rounds = 0 ∧
      t.withoutDetail.droppedSteps = t.droppedSteps + t.steps ∧
      t.withoutDetail.droppedRounds = t.droppedRounds + t.rounds) := by
  simp only [boundTrace, h, ↓reduceIte]
  by_cases hs : t.size > tb
  · simp [hs, STrace.withoutDetail]
  · simp [hs]; omega

/-! ### Resolving and pruning (DR-026.c13, c14; DR-056.c8, c9) -/

/-- `load(ref)`: the record in the file `_safe_id(ref)` names, if any. The store's ids are the
records' ids, each in its own file. -/
def load (store : List String) (ref : String) : Option String :=
  store.find? (fun id => safeId id == safeId ref)

/-- `FileSessionStore.resolve`: an exact id, else the one id the reference is a prefix of. -/
@[py_mirror "logic.persistence.FileSessionStore.resolve"]
def resolve (store : List String) (ref : String) : Option String :=
  match load store ref with
  | some r => some r
  | none =>
    match store.filter (fun id => id.startsWith ref) with
    | [r] => some r
    | _ => none

theorem inj_of_nodup_map {β γ : Type} {f : β → γ} : ∀ {l : List β}, (l.map f).Nodup →
    ∀ {a b : β}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, ha, _, _ => by simp at ha
  | x :: xs, h, a, b, ha, hb, hab => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    simp only [List.mem_cons] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · rfl
    · exact absurd hab.symm (h.1 b hb)
    · exact absurd hab (h.1 a ha)
    · exact inj_of_nodup_map h.2 ha hb hab

/-- DR-026.c13: `--resume` takes an id (of a store whose files are one per id) or an
unambiguous prefix of one; an ambiguous prefix finds nothing. -/
@[dr_claim "DR-026.c13"]
theorem resolve_id_or_prefix (store : List String) (ref : String)
    (hfiles : (store.map safeId).Nodup) :
    (ref ∈ store → resolve store ref = some ref) ∧
    (load store ref = none → ∀ r, store.filter (fun id => id.startsWith ref) = [r] →
      resolve store ref = some r) ∧
    (load store ref = none → (store.filter (fun id => id.startsWith ref)).length ≥ 2 →
      resolve store ref = none) := by
  refine ⟨fun hin => ?_, fun hl r hr => by simp [resolve, hl, hr], fun hl h2 => ?_⟩
  · have hsome : (load store ref).isSome := by
      unfold load; rw [List.find?_isSome]; exact ⟨ref, hin, by simp⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hxm := List.mem_of_find?_eq_some hx
    have hxp : safeId x = safeId ref := by have := List.find?_some hx; simpa using this
    have : x = ref := by
      exact inj_of_nodup_map hfiles hxm hin hxp
    simp [resolve, hx, this]
  · simp only [resolve, hl]
    split
    · rename_i r h; rw [h] at h2; simp at h2
    · rfl

/-! ### Listing by file (#89) -/

/-- A session file: its name without `.json`, and the id its record holds. -/
structure SFile where
  name : String
  id : String
  deriving DecidableEq, Repr

/-- What `FileSessionStore._read` reads from a file of format 1: `from_dict` refuses a record
with no id, and the last check reads a record only from the file its own id names
(`_path(record.id)`); a copy under another name is skipped with a note. -/
@[py_mirror "logic.persistence.FileSessionStore._read"]
def readFile (f : SFile) : Option String :=
  if f.id != "" && f.name == safeId f.id then some f.id else none

/-- `FileSessionStore.list`, as the ids it lists (its sort by `updated_at` aside). -/
@[py_mirror "logic.persistence.FileSessionStore.list"]
def listed (fs : List SFile) : List String := fs.filterMap readFile

/-- `FileSessionStore.load`: the file `_path(ref)` names, read as `_read` reads it. -/
@[py_mirror "logic.persistence.FileSessionStore.load"]
def loadFile (fs : List SFile) (ref : String) : Option String :=
  (fs.find? (fun f => f.name == safeId ref)).bind readFile

/-- `list` before #89, untagged: every file's record, whatever the file was called. -/
def listedBefore (fs : List SFile) : List String := fs.map (·.id)

theorem mem_listed {fs : List SFile} {r : String} :
    r ∈ listed fs ↔ ∃ f ∈ fs, f.id ≠ "" ∧ f.name = safeId f.id ∧ f.id = r := by
  unfold listed readFile
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨f, hf, h⟩
    split at h
    · rename_i hn; simp at h hn; exact ⟨f, hf, hn.1, hn.2, h⟩
    · simp at h
  · rintro ⟨f, hf, he, hn, rfl⟩
    exact ⟨f, hf, by simp [he, hn]⟩

/-- DR-026.c13: "`autose --resume <id>` takes an id or an unambiguous prefix of one." With
files named as a directory names them (no two alike), every session the store lists is listed
once, its id names its own file, so `resolve_id_or_prefix`'s premise holds of what is listed,
and `load` by that id reads that session; a copy saved under another name is not listed (#89). -/
@[dr_claim "DR-026.c13"]
theorem each_listed_session_resumable (fs : List SFile) (hn : (fs.map (·.name)).Nodup) :
    ((listed fs).map safeId).Nodup ∧ (∀ r ∈ listed fs, loadFile fs r = some r) := by
  constructor
  · induction fs with
    | nil => simp [listed]
    | cons f rest ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
      have ih := ih hn.2
      by_cases hf : f.id ≠ "" ∧ f.name = safeId f.id
      · have hl : listed (f :: rest) = f.id :: listed rest := by
          simp [listed, readFile, hf.1, hf.2]
        rw [hl, List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih⟩
        obtain ⟨r, hr, hsr⟩ := List.mem_map.mp hm
        obtain ⟨g, hg, _, hgn, rfl⟩ := mem_listed.mp hr
        exact hn.1 ⟨g, hg, by rw [hgn, hsr, hf.2]⟩
      · have hl : listed (f :: rest) = listed rest := by
          have : (f.id != "" && f.name == safeId f.id) = false := by
            by_cases h1 : f.id = "" <;> simp_all
          simp [listed, readFile, this]
        rw [hl]; exact ih
  · intro r hr
    obtain ⟨g, hg, hge, hgn, rfl⟩ := mem_listed.mp hr
    unfold loadFile
    have hsome : (fs.find? (fun f => f.name == safeId g.id)).isSome := by
      rw [List.find?_isSome]; exact ⟨g, hg, by simp [hgn]⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hsome
    have hxm := List.mem_of_find?_eq_some hx
    have hxn : x.name = safeId g.id := by have := List.find?_some hx; simpa using this
    have : x = g := inj_of_nodup_map hn hxm hg (by rw [hxn, hgn])
    subst this
    simp [hx, readFile, hgn, hge]

/-- The copy in #89, before the fix: a session file and a copy of it under another name list
as two sessions with one id, and `load` by that id reaches only the first. Untagged. -/
theorem copy_listed_twice_before :
    let fs := [SFile.mk "20261208-101500-a1b2c3" "20261208-101500-a1b2c3",
               SFile.mk "copy-of-it" "20261208-101500-a1b2c3"]
    ¬ (listedBefore fs).Nodup ∧ listed fs = ["20261208-101500-a1b2c3"] := by decide +kernel

/-- The newest `max(1, cap)` by mtime kept, the rest unlinked: `_prune` on the files it
counts. Before #176 it counted every file. -/
def prune {α : Type} (mtime : α → Nat) (cap : Nat) (files : List α) : List α :=
  (files.mergeSort (fun a b => mtime a ≥ mtime b)).take (max 1 cap)

def pruned {α : Type} (mtime : α → Nat) (cap : Nat) (files : List α) : List α :=
  (files.mergeSort (fun a b => mtime a ≥ mtime b)).drop (max 1 cap)

/-- At most the cap's worth survive `prune`, and every one kept is at least as recent as every
one removed. -/
theorem prune_keeps_most_recent {α : Type} (mtime : α → Nat) (cap : Nat) (files : List α) :
    (prune mtime cap files).length ≤ max 1 cap ∧
    (∀ f ∈ prune mtime cap files, ∀ g ∈ pruned mtime cap files, mtime f ≥ mtime g) ∧
    (∀ f, f ∈ files ↔ f ∈ prune mtime cap files ++ pruned mtime cap files) := by
  refine ⟨by simp only [prune, List.length_take]; exact Nat.min_le_left _ _,
    fun f hf g hg => ?_, fun f => ?_⟩
  · have hs := List.pairwise_mergeSort (le := fun a b : α => decide (mtime a ≥ mtime b))
      (by intro a b c h1 h2; simp at h1 h2 ⊢; omega)
      (by intro a b; simp; omega) files
    rw [← List.take_append_drop (max 1 cap) (files.mergeSort _)] at hs
    have := (List.pairwise_append.mp hs).2.2 f hf g hg
    simpa using this
  · simp only [prune, pruned, List.take_append_drop]
    exact (List.mergeSort_perm files _).mem_iff.symm

def isHex (c : Char) : Bool := c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- `_is_session_name`: shaped like an id `new_session_id` makes, `YYYYMMDD-HHMMSS-` and six
lowercase hex digits (`[0-9]{8}-[0-9]{6}-[0-9a-f]{6}`). -/
@[py_mirror "logic.persistence._is_session_name"]
def idShaped (n : String) : Bool :=
  match n.toList with
  | [y1, y2, y3, y4, m1, m2, d1, d2, '-', h1, h2, i1, i2, s1, s2, '-', x1, x2, x3, x4, x5, x6] =>
    [y1, y2, y3, y4, m1, m2, d1, d2, h1, h2, i1, i2, s1, s2].all Char.isDigit &&
      [x1, x2, x3, x4, x5, x6].all isHex
  | _ => false

/-- `FileSessionStore._prune` since #176: the files named like a session id are pruned as
`prune` prunes, and every other file is kept. `name` is a file's name without `.json`. -/
@[py_mirror "logic.persistence.FileSessionStore._prune"]
def pruneSessions {α : Type} (name : α → String) (mtime : α → Nat) (cap : Nat) (files : List α) :
    List α :=
  prune mtime cap (files.filter (idShaped ∘ name)) ++ files.filter (fun f => !idShaped (name f))

/-- `_prune` before #176, untagged: every file counted. -/
def pruneBefore {α : Type} (mtime : α → Nat) (cap : Nat) (files : List α) : List α :=
  prune mtime cap files

/-- DR-026.c14 and DR-056.c9: at most the cap's worth of sessions survive a prune, and every
one kept is at least as recent as every one removed. Nothing but the mtime is consulted among
sessions, so a closed session (its queue inside its file) goes the same way as any other. -/
@[dr_claim "DR-026.c14" "DR-056.c9"]
theorem sessions_pruned_most_recent {α : Type} (name : α → String) (mtime : α → Nat) (cap : Nat)
    (files : List α) :
    let ss := files.filter (idShaped ∘ name)
    (prune mtime cap ss).length ≤ max 1 cap ∧
    (∀ f ∈ prune mtime cap ss, ∀ g ∈ pruned mtime cap ss, mtime f ≥ mtime g) ∧
    (∀ f ∈ files, idShaped (name f) = true →
      (f ∈ pruneSessions name mtime cap files ↔ f ∉ pruned mtime cap ss ∨ f ∈ prune mtime cap ss)) := by
  intro ss
  have ⟨h1, h2, h3⟩ := prune_keeps_most_recent mtime cap ss
  refine ⟨h1, h2, fun f hf hid => ?_⟩
  have hss : f ∈ ss := List.mem_filter.mpr ⟨hf, by simpa using hid⟩
  constructor
  · intro hk
    rcases List.mem_append.mp hk with h | h
    · exact Or.inr h
    · simp [hid] at h
  · intro h
    rcases h with h | h
    · rcases List.mem_append.mp ((h3 f).mp hss) with h' | h'
      · exact List.mem_append_left _ h'
      · exact absurd h' h
    · exact List.mem_append_left _ h

/-- DR-026.c18: "Pruning counts only files named as an AutoSE session id is named
(`YYYYMMDD-HHMMSS-` and six hex digits), and leaves every other file in the directory, such as a
copy saved under another name, where it is." Every file not named like an id is kept, and only
files named like one are counted toward the cap or removed. -/
@[dr_claim "DR-026.c18"]
theorem prune_counts_only_session_names {α : Type} (name : α → String) (mtime : α → Nat)
    (cap : Nat) (files : List α) :
    (∀ f ∈ files, idShaped (name f) = false → f ∈ pruneSessions name mtime cap files) ∧
    (∀ f ∈ files, f ∉ pruneSessions name mtime cap files → idShaped (name f) = true) ∧
    ((pruneSessions name mtime cap files).filter (idShaped ∘ name)).length ≤ max 1 cap := by
  refine ⟨fun f hf h => List.mem_append_right _ (List.mem_filter.mpr ⟨hf, by simp [h]⟩),
    fun f hf hk => ?_, ?_⟩
  · cases h : idShaped (name f)
    · exact absurd (List.mem_append_right _ (List.mem_filter.mpr ⟨hf, by simp [h]⟩)) hk
    · rfl
  · have hp : (prune mtime cap (files.filter (idShaped ∘ name))).filter (idShaped ∘ name) =
        prune mtime cap (files.filter (idShaped ∘ name)) := by
      apply List.filter_eq_self.mpr
      intro a ha
      have := ((prune_keeps_most_recent mtime cap _).2.2 a).mpr (List.mem_append_left _ ha)
      exact (List.mem_filter.mp this).2
    have ho : (files.filter (fun f => !idShaped (name f))).filter (idShaped ∘ name) = [] := by
      rw [List.filter_eq_nil_iff]; intro a ha; simp at ha ⊢; exact ha.2
    simp only [pruneSessions, List.filter_append, hp, ho, List.append_nil]
    exact (prune_keeps_most_recent mtime cap _).1

/-- The #89 copy at a cap of 1: before #176 the copy, newer, took the session's place; now the
session stays and the copy is left alone. Untagged. -/
theorem copy_no_longer_takes_the_slot :
    let fs : List (String × Nat) := [("20261208-101500-a1b2c3", 1), ("20261208-101500-a1b2c3 (copy)", 2)]
    ("20261208-101500-a1b2c3", 1) ∈ pruneSessions (·.1) (·.2) 1 fs ∧
    ("20261208-101500-a1b2c3 (copy)", 2) ∈ pruneSessions (·.1) (·.2) 1 fs := by
  refine ⟨List.mem_append_left _ ?_, List.mem_append_right _ (by decide +kernel)⟩
  have h := (prune_keeps_most_recent (α := String × Nat) (·.2) 1
    ([("20261208-101500-a1b2c3", 1), ("20261208-101500-a1b2c3 (copy)", 2)].filter
      (idShaped ∘ (·.1)))).2.2 ("20261208-101500-a1b2c3", 1)
  have hf : [("20261208-101500-a1b2c3", 1), ("20261208-101500-a1b2c3 (copy)", 2)].filter
      (idShaped ∘ (fun p : String × Nat => p.1)) = [("20261208-101500-a1b2c3", 1)] := by
    decide +kernel
  rw [hf] at h ⊢
  rcases List.mem_append.mp (h.mp (by simp)) with h' | h'
  · exact h'
  · simp [pruned, List.drop] at h'

/-! ### Restoring session memory (DR-026.c15); `-1` as no bound (DR-030.c1, #55) and `0` taken
literally (DR-030.c15, #55) -/

/-- Python's `s[:m]`, where `none` (no bound) keeps everything. -/
def sliceTo {β : Type} (s : List β) : Option Nat → List β
  | none => s
  | some k => s.take k

/-- `SessionMemory.__init__` (fixed in #55): `DEFAULT if v is None else count_limit(v, minimum=0)`.
Unset (`none`) keeps the default, any negative is DR-030's "no limit" (`none`), and zero or a
positive value is used as given. -/
@[py_mirror "logic.common.memory.SessionMemory.__init__"]
def effective : Option Int → Nat → Option Nat
  | none, default => some default
  | some c, _ => if c < 0 then none else some c.toNat

/-- `SessionMemory.__init__` for `max_exchange_chars` (#26): `DEFAULT if v is None else
count_limit(v)`, so a negative is "no limit" and zero is raised to one. -/
def effectiveCap : Option Int → Nat → Option Nat
  | none, default => some default
  | some c, _ => if c < 0 then none else some (max 1 c.toNat)

/-- `while self._over_verbatim(): pop(0)`: keep the newest `k`, or everything when unbounded. -/
def keepNewest {β : Type} (xs : List β) : Option Nat → List β
  | none => xs
  | some k => xs.drop (xs.length - k)

/-- `SessionMemory.restore` (the summary already stripped). -/
@[py_mirror "logic.common.memory.SessionMemory.restore"]
def memRestore (maxSummary maxVerbatim maxExchange : Option Nat) (summary : List Char)
    (exchanges : List (String × String)) : List Char × List (String × String) :=
  (sliceTo summary maxSummary,
   keepNewest (exchanges.map fun (p, a) =>
     (AutoSE.AgentLoop.cutText maxExchange p, AutoSE.AgentLoop.cutText maxExchange a)) maxVerbatim)

/-- DR-026.c15: whatever a record holds, what `restore` loads is no longer than this session's
bounds allow, and never longer than what was stored. -/
@[dr_claim "DR-026.c15"]
theorem restore_rebounds (cs cv ce : Option Int) (summary : List Char)
    (exchanges : List (String × String)) :
    let r := memRestore (effective cs 2000) (effective cv 4) (effectiveCap ce 100000) summary exchanges
    r.1.length ≤ summary.length ∧ (∀ k, effective cs 2000 = some k → r.1.length ≤ k) ∧
    (∀ k, effective cv 4 = some k → r.2.length ≤ k) ∧ r.2.length ≤ exchanges.length := by
  simp only [memRestore]
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · cases effective cs 2000 <;> simp [sliceTo]; omega
  · simp [hk, sliceTo]; omega
  · simp [hk, keepNewest]; omega
  · cases effective cv 4 <;> simp [keepNewest]

/-- What `restore` loads is within the bounds: at most `v` exchanges, a summary of at most `m`
characters, and each prompt and answer cut to `k` characters plus the marker (#26). -/
theorem restore_bounded (m v k : Nat) (summary : List Char) (exchanges : List (String × String)) :
    let r := memRestore (some m) (some v) (some k) summary exchanges
    r.1.length ≤ m ∧ r.2.length ≤ v ∧
    ∀ e ∈ r.2, e.1.length ≤ k + (AutoSE.AgentLoop.cutMarker k).length ∧
      e.2.length ≤ k + (AutoSE.AgentLoop.cutMarker k).length := by
  simp only [memRestore, sliceTo, keepNewest]
  refine ⟨by simp; exact Nat.min_le_left _ _, by simp; omega, fun e he => ?_⟩
  have := List.mem_of_mem_drop he
  simp only [List.mem_map] at this
  obtain ⟨⟨p, a⟩, _, rfl⟩ := this
  exact ⟨AutoSE.AgentLoop.cutText_length_le k p, AutoSE.AgentLoop.cutText_length_le k a⟩

/-- DR-004: "Every scope has a hard cap and fails explicitly on overflow rather than growing
unbounded." Session memory with its bounds set (by default 4 exchanges, 2,000 characters of
summary, 100,000 characters per prompt and per answer) stays within them whichever way it is
filled: `record`, with any summariser outputs, keeps a bounded memory bounded (and memory starts
empty, which is bounded), and `restore` loads a bounded memory from any saved record, however large
(#26). The text over the cap is not silently lost: a marker says it was cut. -/
@[dr_claim "DR-004.c3"]
theorem session_memory_hard_cap (cfg : AutoSE.AgentLoop.SessionCfg) (v m k : Nat)
    (hv : cfg.maxVerbatim = some v) (hm : cfg.maxSummary = some m) (hk : cfg.maxExchange = some k) :
    AutoSE.AgentLoop.Bounded v m k {} ∧
    (∀ outs prompt answer s, AutoSE.AgentLoop.Bounded v m k s →
      AutoSE.AgentLoop.Bounded v m k (AutoSE.AgentLoop.record cfg outs prompt answer s).1) ∧
    (∀ summary exchanges,
      let r := memRestore (some m) (some v) (some k) summary exchanges
      AutoSE.AgentLoop.Bounded v m k { summary := String.ofList r.1, exchanges := r.2 }) := by
  refine ⟨AutoSE.AgentLoop.empty_bounded v m k,
    fun outs p a s h => AutoSE.AgentLoop.session_memory_bounded cfg v m k hv hm hk outs p a s h,
    fun summary exchanges => ?_⟩
  have := restore_bounded m v k summary exchanges
  exact ⟨this.2.1, by simpa [String.length_ofList] using this.1, this.2.2⟩

/-- DR-004 (amended, #26): "Each of its prompt and answer is stored cut to `max_exchange_chars`
characters (100,000 by default), followed by a marker saying it was cut from the stored copy, both
when it is recorded and when a saved session is restored." A text within the cap is kept whole and
a longer one is its first `k` characters and the marker; `record` into a memory with room stores
exactly the cut pair; `restore` cuts every saved pair the same way; and the default cap is 100,000. -/
@[dr_claim "DR-004.c13"]
theorem stored_cut_on_record_and_restore (k : Nat) :
    (∀ t : String, (t.length ≤ k → AutoSE.AgentLoop.cutText (some k) t = t) ∧
      (k < t.length → AutoSE.AgentLoop.cutText (some k) t =
        String.ofList (t.toList.take k) ++ AutoSE.AgentLoop.cutMarker k)) ∧
    (∀ (cfg : AutoSE.AgentLoop.SessionCfg) v outs prompt answer (s : AutoSE.AgentLoop.Session),
      cfg.maxVerbatim = some v → cfg.maxExchange = some k → s.exchanges.length < v →
      (AutoSE.AgentLoop.record cfg outs prompt answer s).1.exchanges =
        s.exchanges ++ [(AutoSE.AgentLoop.cutText (some k) prompt,
                         AutoSE.AgentLoop.cutText (some k) answer)]) ∧
    (∀ ms mv summary (exchanges : List (String × String)),
      (memRestore ms mv (some k) summary exchanges).2 =
        keepNewest (exchanges.map fun (p, a) =>
          (AutoSE.AgentLoop.cutText (some k) p, AutoSE.AgentLoop.cutText (some k) a)) mv) ∧
    ({} : AutoSE.AgentLoop.SessionCfg).maxExchange = some 100000 := by
  refine ⟨fun t => ⟨(AutoSE.AgentLoop.exchange_cut_with_marker k t).1,
      fun h => ((AutoSE.AgentLoop.exchange_cut_with_marker k t).2 h).1⟩,
    fun cfg v outs p a s hv hk hl => ?_, fun _ _ _ _ => rfl, rfl⟩
  simp only [AutoSE.AgentLoop.record, hk]
  rw [AutoSE.AgentLoop.rebound_within cfg v hv _ _ _ (by simp; omega)]

/-- DR-004 (amended, #26): "Per DR-030 a repo may lift the cap with `-1`; `0` is raised to `1`, as
for any count (DR-030 §1)". Any negative configured value is no cap, and no cap keeps every text
whole; `0` is a cap of one character; unset is the default. -/
@[dr_claim "DR-004.c15"]
theorem exchange_cap_minus_one_and_zero (d : Nat) :
    (∀ c : Int, c < 0 → effectiveCap (some c) d = none) ∧
    (∀ t, AutoSE.AgentLoop.cutText none t = t) ∧
    effectiveCap (some 0) d = some 1 ∧ effectiveCap none d = some d := by
  refine ⟨fun c hc => by simp [effectiveCap, hc], fun t => rfl, by simp [effectiveCap], rfl⟩

/-- DR-030.c1: "`-1` … normalises to `None` internally, which is what enforcing code branches
on. Any negative value reads the same way." Session memory (fixed in #55; before it, `-1` made
every completed turn raise `IndexError`): with any negative bound, `record` (the full mirror in
`AutoSE.AgentLoop`, summarising included) keeps every exchange and calls no summariser, and
`restore` keeps the whole history and summary. -/
@[dr_claim "DR-030.c1"]
theorem negative_session_memory_unbounded (cv cs ce : Int) (hv : cv < 0) (hs : cs < 0)
    (he : ce < 0) (compress : Bool) (outs : List (Option String)) (s : AutoSE.AgentLoop.Session)
    (prompt answer : String) (summary : List Char) (exchanges : List (String × String)) :
    (AutoSE.AgentLoop.record
        { maxVerbatim := effective (some cv) 4, maxSummary := effective (some cs) 2000, compress,
          maxExchange := effectiveCap (some ce) 100000 }
        outs prompt answer s).1 = { s with exchanges := s.exchanges ++ [(prompt, answer)] } ∧
    memRestore (effective (some cs) 2000) (effective (some cv) 4) (effectiveCap (some ce) 100000)
      summary exchanges = (summary, exchanges) := by
  have h1 : effective (some cv) 4 = none := by simp [effective, hv]
  have h2 : effective (some cs) 2000 = none := by simp [effective, hs]
  have h3 : effectiveCap (some ce) 100000 = none := by simp [effectiveCap, he]
  refine ⟨?_, by simp [memRestore, h1, h2, h3, keepNewest, sliceTo, AutoSE.AgentLoop.cutText]⟩
  simp only [AutoSE.AgentLoop.record, h3, AutoSE.AgentLoop.cutText]
  rw [AutoSE.AgentLoop.rebound_unbounded _ (by simp [h1])]

/-- The #55 input, concretely: with `-1`, six recorded turns are all kept and the summary is
whole. -/
theorem minus_one_session_memory_kept :
    let cfg : AutoSE.AgentLoop.SessionCfg :=
      { maxVerbatim := effective (some (-1)) 4, maxSummary := effective (some (-1)) 2000,
        maxExchange := effectiveCap (some (-1)) 100000 }
    let six := [("q1", "a1"), ("q2", "a2"), ("q3", "a3"), ("q4", "a4"), ("q5", "a5"), ("q6", "a6")]
    (six.foldl (fun s (p, a) => (AutoSE.AgentLoop.record cfg [] p a s).1) {}).exchanges = six ∧
    memRestore (effective (some (-1)) 2000) (effective (some (-1)) 4)
      (effectiveCap (some (-1)) 100000) "summary".toList [] =
      ("summary".toList, []) := by
  decide +kernel

/-- DR-030.c15: session memory's counts have minimum zero, and only leaving them unset picks the
default. Unset gives the defaults (4 exchanges, 2,000 characters). With both set to `0`, `record`
keeps no exchange and calls no summariser (the summary is left as it was), and `restore` loads
nothing. Before #55's fix, `0` meant the defaults, as unset does. -/
@[dr_claim "DR-030.c15" "DR-004.c18"]
theorem zero_session_memory_keeps_nothing (compress : Bool) (outs : List (Option String))
    (s : AutoSE.AgentLoop.Session) (prompt answer : String) (summary : List Char)
    (exchanges : List (String × String)) :
    effective none 4 = some 4 ∧ effective none 2000 = some 2000 ∧
    (AutoSE.AgentLoop.record
        { maxVerbatim := effective (some 0) 4, maxSummary := effective (some 0) 2000, compress }
        outs prompt answer s).1.exchanges = [] ∧
    (AutoSE.AgentLoop.record
        { maxVerbatim := effective (some 0) 4, maxSummary := effective (some 0) 2000, compress }
        outs prompt answer s).2 = [] ∧
    (AutoSE.AgentLoop.record
        { maxVerbatim := effective (some 0) 4, maxSummary := effective (some 0) 2000, compress }
        outs prompt answer s).1.summary = s.summary ∧
    memRestore (effective (some 0) 2000) (effective (some 0) 4) (effectiveCap none 100000)
      summary exchanges = ([], []) := by
  have hz : ∀ d, effective (some 0) d = some 0 := by intro d; simp [effective]
  simp only [hz]
  refine ⟨rfl, rfl, ?_, ?_, ?_, by simp [memRestore, sliceTo, keepNewest]⟩ <;>
    simp only [AutoSE.AgentLoop.record] <;>
    have := AutoSE.AgentLoop.rebound_zero compress (s.exchanges.length + 1) outs
      { s with exchanges := s.exchanges ++
        [(AutoSE.AgentLoop.cutText (some 100000) prompt, AutoSE.AgentLoop.cutText (some 100000) answer)] }
      (by simp)
  · exact this.1
  · exact this.2.2
  · simpa using this.2.1

end AutoSE.Session.Store
