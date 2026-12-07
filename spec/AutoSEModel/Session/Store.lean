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
import AutoSEModel.Outcome
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.Session.Store

/-! ### Ids and file names -/

def safeChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '_'

/-- `_safe_id`. -/
@[py_mirror "logic.persistence._safe_id"]
def safeId (s : String) : String :=
  if (s.toList.filter safeChar).isEmpty then "unnamed" else String.ofList (s.toList.filter safeChar)

theorem safeId_chars (s : String) : ∀ c ∈ (safeId s).toList, safeChar c = true := by
  intro c hc
  unfold safeId at hc
  split at hc
  · revert c; decide
  · rw [String.toList_ofList] at hc; exact (List.mem_filter.mp hc).2

/-- DR-026.c5: what `_path` puts before `.json` is one non-empty path component made of
alphanumerics, `-` and `_`: no `/`, no `.`, so not `.` or `..` either. Nothing derived from an
id can name a file outside the sessions directory. -/
@[dr_claim "DR-026.c5"]
theorem safe_id_cannot_escape (s : String) :
    '/' ∉ (safeId s).toList ∧ '.' ∉ (safeId s).toList ∧ '\\' ∉ (safeId s).toList ∧
    (safeId s).toList ≠ [] := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, ?_⟩
  · have := safeId_chars s _ h; revert this; decide
  · have := safeId_chars s _ h; revert this; decide
  · have := safeId_chars s _ h; revert this; decide
  · unfold safeId; split
    · decide
    · rename_i h; rw [String.toList_ofList]; simpa using h

/-- `%02d`. -/
def pad2 (n : Nat) : List Char := [Char.ofNat (48 + n / 10 % 10), Char.ofNat (48 + n % 10)]

/-- `new_session_id` on a local date (`%Y%m%d`) and a local time of day in seconds. -/
@[py_mirror "logic.persistence.new_session_id"]
def newSessionId (localDate : String) (localSecs : Nat) (suffix : String) : String :=
  localDate ++ "-" ++ String.ofList (pad2 (localSecs / 3600) ++ pad2 (localSecs / 60 % 60) ++
    pad2 (localSecs % 60)) ++ "-" ++ suffix

/-- `time.localtime()` in `America/New_York` on 2026-11-01, for `u` seconds after 00:00 UTC
that day (between 04:00 and 29:00 UTC, all on the local date 20261101): daylight time
(UTC-4) until 06:00 UTC, standard time (UTC-5) after. -/
def nyLocalSecs (u : Nat) : Nat := if u < 6 * 3600 then u - 4 * 3600 else u - 5 * 3600

/-- DR-026.c4: "Ids are `YYYYMMDD-HHMMSS-<random>`: time-ordered so a directory listing is
chronological". They are stamped in *local* time, which runs backwards at the end of daylight
saving: a session started at 01:30 EDT sorts after one started 40 minutes later at 01:10
EST. -/
@[dr_refutes "DR-026.c4" 52]
theorem local_time_ids_not_chronological :
    let u1 := 5 * 3600 + 30 * 60      -- 05:30 UTC = 01:30 EDT
    let u2 := 6 * 3600 + 10 * 60      -- 06:10 UTC = 01:10 EST, forty minutes later
    u1 < u2 ∧
    newSessionId "20261101" (nyLocalSecs u2) "aaaaaa" <
      newSessionId "20261101" (nyLocalSecs u1) "aaaaaa" := by decide +kernel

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
  | .null | .missing => 0

/-- `SessionRecord.from_dict`'s gate: `some why` is a `SessionStoreError` with its
explanation, `none` a record that is parsed. -/
@[py_mirror "logic.persistence.SessionRecord.from_dict"]
def refusal (v : JVal) (id : String) : Option String :=
  if pyInt v > 1 then some "this session was written by a newer AutoSE"
  else if id == "" then some "stored session has no id"
  else none

/-- What the newer AutoSE this check exists for writes is refused. -/
theorem newer_int_version_refused (n : Int) (h : n > 1) : (refusal (.int n) "x").isSome := by
  simp [refusal, pyInt, h]

/-- DR-026.c7: "A record naming a version this build does not understand is **refused with
an explanation** rather than parsed optimistically". Only versions above 1 are refused: a
record saying `"version": "2.0"`, `0`, `-3`, `null`, or nothing at all reads as version 0 and is
parsed as a version-1 record. -/
@[dr_refutes "DR-026.c7" 53]
theorem odd_versions_parsed_optimistically :
    refusal (.str "2.0") "x" = none ∧ refusal (.int 0) "x" = none ∧
    refusal (.int (-3)) "x" = none ∧ refusal .missing "x" = none := by
  decide +kernel

/-! ### What is stored (DR-026.c8): fact tables checked against the source -/

/-- The keys `TurnRecord.to_dict` writes (`trace` only when there is one). -/
@[py_mirror "logic.persistence.TurnRecord.to_dict"]
def storedTurnKeys : List String :=
  ["prompt", "answer", "tier", "stop_reason", "prompt_tokens", "completion_tokens",
   "files_changed", "changes", "undone", "requirements", "route", "trace"]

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
as well; an aborted run records nothing. -/
@[dr_claim "DR-026.c1"]
theorem every_turn_saved (e : AutoSE.Outcome.RunEnd) :
    (finishTurn e).1 = true → (finishTurn e).2 = true := by
  cases e <;> simp [finishTurn]

/-! ### `bounded`: the caps on stored content (DR-026.c11, c12; DR-055.c6) -/

structure SChange where
  path : String
  /-- `len(before or b"") + len(after or b"")`. -/
  size : Nat
  restorable : Bool := true
  reason : String := ""
  deriving DecidableEq, Repr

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

def trimChange (c : SChange) : SChange :=
  { c with size := 0, restorable := false,
           reason := if c.reason == "" then storedTooLarge else c.reason }

def boundChanges (maxC : Nat) : List SChange → Nat → List SChange × Nat
  | [], b => ([], b)
  | c :: cs, b =>
    if !c.restorable || c.size > maxC || c.size > b then
      let (rest, b') := boundChanges maxC cs b
      (trimChange c :: rest, b')
    else
      let (rest, b') := boundChanges maxC cs (b - c.size)
      (c :: rest, b')

def boundTrace (t : Option STrace) (tb : Nat) : Option STrace × Nat :=
  match t with
  | some tr => if tr.hasSteps then
      (if tr.size > tb then (some tr.withoutDetail, tb) else (some tr, tb - tr.size))
    else (some tr, tb)
  | none => (none, tb)

/-- One turn under the remaining budgets. -/
def boundTurn (maxC : Nat) (t : STurn) (b tb : Nat) : STurn × Nat × Nat :=
  let (cs, b') := boundChanges maxC t.changes b
  let (tr, tb') := boundTrace t.trace tb
  ({ t with changes := cs, trace := tr }, b', tb')

/-- The turns, newest first, each spending what the newer ones left. -/
def boundRev (maxC : Nat) : List STurn → Nat → Nat → List STurn
  | [], _, _ => []
  | t :: ts, b, tb =>
    let (t', b', tb') := boundTurn maxC t b tb
    t' :: boundRev maxC ts b' tb'

/-- `SessionRecord.bounded`. -/
@[py_mirror "logic.persistence.SessionRecord.bounded"]
def bounded (maxC maxS maxT : Nat) (turns : List STurn) : List STurn :=
  (boundRev maxC turns.reverse maxS maxT).reverse

def defaultMaxChange : Nat := 256 * 1024
def defaultMaxSession : Nat := 8 * 1024 * 1024
def defaultMaxTrace : Nat := 2 * 1024 * 1024

/-- Budget left after the newest-first pass over `ts`. -/
def spent (maxC : Nat) : List STurn → Nat → Nat → Nat × Nat
  | [], b, tb => (b, tb)
  | t :: ts, b, tb => let (_, b', tb') := boundTurn maxC t b tb; spent maxC ts b' tb'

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

/-- DR-026.c12 (and DR-055.c6's "newest turn first"): both budgets are spent newest-turn-first.
However long the older history, the newest turns keep exactly what they would keep alone. -/
@[dr_claim "DR-026.c12"]
theorem newest_first (maxC maxS maxT : Nat) (older newer : List STurn) :
    (bounded maxC maxS maxT (older ++ newer)).drop older.length =
      bounded maxC maxS maxT newer := by
  simp only [bounded, List.reverse_append]
  rw [boundRev_append, List.reverse_append]
  have : (boundRev maxC older.reverse (spent maxC newer.reverse maxS maxT).1
      (spent maxC newer.reverse maxS maxT).2).reverse.length = older.length := by
    simp [length_boundRev]
  rw [List.drop_left' this]

/-- DR-026.c11: "256 KiB per file, 8 MiB per session." `bounded` caps a turn's `changes` but
never looks at its `undone` list: a change an undo put back keeps its full content in the
session file, past both caps. -/
@[dr_refutes "DR-026.c11" 54]
theorem undone_content_not_capped :
    let big : SChange := ⟨"bundle.js", 9 * 1024 * 1024, true, ""⟩
    let out := bounded defaultMaxChange defaultMaxSession defaultMaxTrace [{ undone := [big] }]
    out = [{ undone := [big] }] ∧ big.size > defaultMaxChange ∧ big.size > defaultMaxSession := by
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

/-- `FileSessionStore._prune`: newest `max(1, cap)` by mtime kept, the rest unlinked. -/
@[py_mirror "logic.persistence.FileSessionStore._prune"]
def prune {α : Type} (mtime : α → Nat) (cap : Nat) (files : List α) : List α :=
  (files.mergeSort (fun a b => mtime a ≥ mtime b)).take (max 1 cap)

def pruned {α : Type} (mtime : α → Nat) (cap : Nat) (files : List α) : List α :=
  (files.mergeSort (fun a b => mtime a ≥ mtime b)).drop (max 1 cap)

/-- DR-026.c14 and DR-056.c9: at most the cap's worth of sessions survive a prune, and every
one kept is at least as recent as every one removed. Nothing but the mtime is consulted, so a
closed session (its queue inside its file) goes the same way as any other. -/
@[dr_claim "DR-026.c14" "DR-056.c9"]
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

/-- `while self._over_verbatim(): pop(0)`: keep the newest `k`, or everything when unbounded. -/
def keepNewest {β : Type} (xs : List β) : Option Nat → List β
  | none => xs
  | some k => xs.drop (xs.length - k)

/-- `SessionMemory.restore` (the summary already stripped). -/
@[py_mirror "logic.common.memory.SessionMemory.restore"]
def memRestore (maxSummary maxVerbatim : Option Nat) (summary : List Char)
    (exchanges : List (String × String)) : List Char × List (String × String) :=
  (sliceTo summary maxSummary, keepNewest exchanges maxVerbatim)

/-- DR-026.c15: whatever a record holds, what `restore` loads is no longer than this session's
bounds allow, and never longer than what was stored. -/
@[dr_claim "DR-026.c15"]
theorem restore_rebounds (cs cv : Option Int) (summary : List Char)
    (exchanges : List (String × String)) :
    let r := memRestore (effective cs 2000) (effective cv 4) summary exchanges
    r.1.length ≤ summary.length ∧ (∀ k, effective cs 2000 = some k → r.1.length ≤ k) ∧
    (∀ k, effective cv 4 = some k → r.2.length ≤ k) ∧ r.2.length ≤ exchanges.length := by
  simp only [memRestore]
  refine ⟨?_, fun k hk => ?_, fun k hk => ?_, ?_⟩
  · cases effective cs 2000 <;> simp [sliceTo]; omega
  · simp [hk, sliceTo]; omega
  · simp [hk, keepNewest]; omega
  · cases effective cv 4 <;> simp [keepNewest]

/-- DR-030.c1: "`-1` … normalises to `None` internally, which is what enforcing code branches
on. Any negative value reads the same way." Session memory (fixed in #55; before it, `-1` made
every completed turn raise `IndexError`): with any negative bound, `record` (the full mirror in
`AutoSE.AgentLoop`, summarising included) keeps every exchange and calls no summariser, and
`restore` keeps the whole history and summary. -/
@[dr_claim "DR-030.c1"]
theorem negative_session_memory_unbounded (cv cs : Int) (hv : cv < 0) (hs : cs < 0)
    (compress : Bool) (outs : List (Option String)) (s : AutoSE.AgentLoop.Session)
    (prompt answer : String) (summary : List Char) (exchanges : List (String × String)) :
    (AutoSE.AgentLoop.record
        { maxVerbatim := effective (some cv) 4, maxSummary := effective (some cs) 2000, compress }
        outs prompt answer s).1 = { s with exchanges := s.exchanges ++ [(prompt, answer)] } ∧
    memRestore (effective (some cs) 2000) (effective (some cv) 4) summary exchanges =
      (summary, exchanges) := by
  have h1 : effective (some cv) 4 = none := by simp [effective, hv]
  have h2 : effective (some cs) 2000 = none := by simp [effective, hs]
  refine ⟨?_, by simp [memRestore, h1, h2, keepNewest, sliceTo]⟩
  simp only [AutoSE.AgentLoop.record]
  rw [AutoSE.AgentLoop.rebound_unbounded _ (by simp [h1])]

/-- The #55 input, concretely: with `-1`, six recorded turns are all kept and the summary is
whole. -/
theorem minus_one_session_memory_kept :
    let cfg : AutoSE.AgentLoop.SessionCfg :=
      { maxVerbatim := effective (some (-1)) 4, maxSummary := effective (some (-1)) 2000 }
    let six := [("q1", "a1"), ("q2", "a2"), ("q3", "a3"), ("q4", "a4"), ("q5", "a5"), ("q6", "a6")]
    (six.foldl (fun s (p, a) => (AutoSE.AgentLoop.record cfg [] p a s).1) {}).exchanges = six ∧
    memRestore (effective (some (-1)) 2000) (effective (some (-1)) 4) "summary".toList [] =
      ("summary".toList, []) := by
  decide +kernel

/-- DR-030.c15: session memory's counts have minimum zero, and only leaving them unset picks the
default. Unset gives the defaults (4 exchanges, 2,000 characters). With both set to `0`, `record`
keeps no exchange and calls no summariser (the summary is left as it was), and `restore` loads
nothing. Before #55's fix, `0` meant the defaults, as unset does. -/
@[dr_claim "DR-030.c15"]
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
    memRestore (effective (some 0) 2000) (effective (some 0) 4) summary exchanges = ([], []) := by
  have hz : ∀ d, effective (some 0) d = some 0 := by intro d; simp [effective]
  simp only [hz]
  refine ⟨rfl, rfl, ?_, ?_, ?_, by simp [memRestore, sliceTo, keepNewest]⟩ <;>
    simp only [AutoSE.AgentLoop.record] <;>
    have := AutoSE.AgentLoop.rebound_zero compress (s.exchanges.length + 1) outs
      { s with exchanges := s.exchanges ++ [(prompt, answer)] } (by simp)
  · exact this.1
  · exact this.2.2
  · simpa using this.2.1

end AutoSE.Session.Store
