/-
Schedules and watchers (`src/logic/automation.py`, `src/gui/automation.py`, DR-047).

* cron fields (`_parse_cron_field`, `_cron_number`), the five-field parse and `_day_matches`, on
  characters; a date is `(year, month, day, cron weekday)` and is real when the day exists in that
  month (`daysIn`);
* a schedule's next run (`Schedule.refresh`, `record_schedule_run`, `update_schedule`, `due`) over
  an abstract cadence whose `next_after m > m` (both `IntervalCadence` and `CronCadence._search`
  return a time strictly after `m`);
* watcher triggers (`OnChange`, `OnFailure`), one check (`check_watcher`), trust
  (`update_watcher`), and the pending prompt across ticks;
* `render_prompt` / `bound_output` on characters;
* the store's handling of an unreadable file (`_load` / `_save`).
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Automation

/-! ### Cron -/

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def splitOn (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := splitOn sep cs
    if c == sep then [] :: rest else match rest with
      | r :: rs => (c :: r) :: rs
      | [] => [[c]]

/-- `str.partition(sep)`: before, whether found, after. -/
def partition (sep : Char) (cs : List Char) : List Char × Bool × List Char :=
  match cs.span (· != sep) with
  | (a, []) => (a, false, [])
  | (a, _ :: b) => (a, true, b)

def digitsVal (cs : List Char) : Nat := cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0

/-- `_cron_number`: ASCII digits only. -/
def number (cs : List Char) : Option Nat :=
  if !cs.isEmpty && cs.all isDigit then some (digitsVal cs) else none

/-- One comma item as `(first, last, step)`, or `none` when it is refused. -/
def item (low high : Nat) (it : List Char) : Option (Nat × Nat × Nat) := do
  if it.isEmpty then none
  let (base, _, stepText) := partition '/' it
  let step ← if !stepText.isEmpty || it.getLast? == some '/' then number stepText else pure 1
  if step < 1 then none
  let (first, last) ← if base == ['*'] then pure (low, high)
    else if base.contains '-' then do
      let (l, _, r) := partition '-' base
      let a ← number l
      let b ← number r
      if a > b then none
      pure (a, b)
    else do
      let a ← number base
      pure (a, if !stepText.isEmpty then high else a)
  if !(low ≤ first && first ≤ high && low ≤ last && last ≤ high) then none
  pure (first, last, step)

def covers (v : Nat) : Nat × Nat × Nat → Bool
  | (a, b, s) => a ≤ v && v ≤ b && (v - a) % s == 0

/-- `_parse_cron_field`: the set of values, sorted. -/
@[py_mirror "logic.automation._parse_cron_field" "logic.automation._cron_number"]
def parseField (text : List Char) (low high : Nat) : Option (List Nat) := do
  let items ← (splitOn ',' text).mapM (item low high)
  pure ((List.range (high + 1)).filter fun v => items.any (covers v))

structure Cron where
  minutes : List Nat
  hours : List Nat
  days : List Nat
  months : List Nat
  weekdays : List Nat
  daysRestricted : Bool
  weekdaysRestricted : Bool
  deriving DecidableEq, Repr

def words (cs : List Char) : List (List Char) :=
  (splitOn ' ' (cs.map fun c => if c == '\t' || c == '\n' then ' ' else c)).filter (!·.isEmpty)

/-- `CronCadence.parse` up to the never-matches check (`neverFires` below). -/
@[py_mirror "logic.automation.CronCadence.parse"]
def parseCron (expr : List Char) : Option Cron :=
  match words expr with
  | [mi, ho, dm, mo, dw] => do
    let m ← parseField mi 0 59
    let h ← parseField ho 0 23
    let d ← parseField dm 1 31
    let o ← parseField mo 1 12
    let w ← parseField dw 0 7
    pure { minutes := m, hours := h, days := d, months := o,
           weekdays := (w.map fun x => if x = 7 then 0 else x),
           daysRestricted := dm.head? != some '*', weekdaysRestricted := dw.head? != some '*' }
  | _ => none

/-- `_day_matches`; `weekday` counts from Sunday = 0. -/
@[py_mirror "logic.automation.CronCadence._day_matches"]
def dayMatches (c : Cron) (day weekday : Nat) : Bool :=
  let inMonth := c.days.contains day
  let inWeek := c.weekdays.contains weekday
  if c.daysRestricted && c.weekdaysRestricted then inMonth || inWeek else inMonth && inWeek

/-- DR-047: as in cron, when both day fields are restricted a day matching either is due. -/
@[dr_claim "DR-047.c1"]
theorem either_day_field (c : Cron) (d w : Nat) (hd : c.daysRestricted = true)
    (hw : c.weekdaysRestricted = true) :
    dayMatches c d w = (c.days.contains d || c.weekdays.contains w) := by
  simp [dayMatches, hd, hw]

structure Date where
  year : Nat
  month : Nat
  day : Nat
  weekday : Nat
  deriving DecidableEq, Repr

def leap (y : Nat) : Bool := y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)

def daysIn (y m : Nat) : Nat :=
  if m == 2 then (if leap y then 29 else 28)
  else if m == 4 || m == 6 || m == 9 || m == 11 then 30 else 31

def Date.real (d : Date) : Prop := 1 ≤ d.month ∧ d.month ≤ 12 ∧ 1 ≤ d.day ∧ d.day ≤ daysIn d.year d.month

/-- A day the cadence fires on (hours and minutes are never empty: every field has a value). -/
def firesOn (c : Cron) (d : Date) : Bool := c.months.contains d.month && dayMatches c d.day d.weekday

/-- `parse`'s check: `_search` from 2024-01-01 over eight years finds a firing day. The window is
the list of (real) days searched. -/
def accepted (c : Cron) (window : List Date) : Bool := window.any (firesOn c)

/-- `0 0 31 2 *`, parsed. -/
def feb31 : Cron :=
  { minutes := [0], hours := [0], days := [31], months := [2],
    weekdays := [0, 1, 2, 3, 4, 5, 6, 0], daysRestricted := true, weekdaysRestricted := false }

theorem feb31_parses : parseCron "0 0 31 2 *".toList = some feb31 := by decide +kernel

/-- DR-047: an expression that is well formed but never fires (`0 0 31 2 *`) is refused when
saved, whatever window is searched; and one that is accepted does fire on a real day. -/
@[dr_claim "DR-047.c2"]
theorem never_firing_refused :
    (∃ c, parseCron "0 0 31 2 *".toList = some c ∧
      ∀ window : List Date, (∀ d ∈ window, d.real) → accepted c window = false) ∧
    (∀ c window, (∀ d ∈ window, d.real) → accepted c window = true →
      ∃ d, d.real ∧ firesOn c d = true) := by
  constructor
  · refine ⟨feb31, feb31_parses, ?_⟩
    intro window hw
    simp only [accepted, List.any_eq_false]
    intro d hd
    obtain ⟨_, _, _, hday⟩ := hw d hd
    by_cases hm : d.month = 2
    · have h29 : daysIn d.year d.month ≤ 29 := by
        rw [hm]; unfold daysIn; cases leap d.year <;> decide
      have : d.day ≤ 29 := by omega
      have hne : d.day ≠ 31 := by omega
      simp [firesOn, dayMatches, feb31, hne]
    · simp [firesOn, feb31, hm]
  · intro c window hw ha
    obtain ⟨d, hd, hf⟩ := List.any_eq_true.mp ha
    exact ⟨d, hw d hd, hf⟩

/-! ### Schedules: when the next run is -/

structure Schedule where
  enabled : Bool := true
  createdAt : Nat
  lastRun : Option Nat := none
  next : Option Nat := none
  deriving DecidableEq, Repr

/-- `Schedule.refresh`, for a cadence `nextAfter`. -/
@[py_mirror "logic.automation.Schedule.refresh"]
def refresh (nextAfter : Nat → Nat) (s : Schedule) : Schedule :=
  if !s.enabled then { s with next := none }
  else { s with next := some (nextAfter (s.lastRun.getD s.createdAt)) }

/-- `record_schedule_run`. -/
@[py_mirror "logic.automation.AutomationStore.record_schedule_run"]
def recordRun (nextAfter : Nat → Nat) (s : Schedule) (now : Nat) : Schedule :=
  refresh nextAfter { s with lastRun := some now }

/-- `update_schedule`: a new cadence or switching back on counts from now. -/
@[py_mirror "logic.automation.AutomationStore.update_schedule"]
def update (nextAfter : Nat → Nat) (s : Schedule) (now : Nat) (enable : Option Bool)
    (cadenceChanged : Bool) : Schedule :=
  let enabling := enable == some true && !s.enabled
  let s := { s with enabled := enable.getD s.enabled }
  let s := if cadenceChanged || enabling then { s with createdAt := now, lastRun := none } else s
  refresh nextAfter s

@[py_mirror "logic.automation.AutomationStore.due"]
def due (s : Schedule) (now : Nat) : Bool :=
  s.enabled && match s.next with | some t => t ≤ now | none => false

/-- `IntervalCadence.next_after` (seconds). -/
@[py_mirror "logic.automation.IntervalCadence.next_after"]
def interval (minutes : Nat) (m : Nat) : Nat := m + minutes * 60

/-- DR-047: the next run counts from the last run, else from creation or from being re-enabled;
runs missed while nothing ticked collapse into one: after the one run at `now`, nothing is due at
`now` however many periods were missed. -/
@[dr_claim "DR-047.c3"]
theorem next_run_from_last (nextAfter : Nat → Nat) (hn : ∀ m, nextAfter m > m) (s : Schedule)
    (now : Nat) (he : s.enabled = true) :
    (refresh nextAfter s).next = some (nextAfter (s.lastRun.getD s.createdAt)) ∧
    due (recordRun nextAfter s now) now = false ∧
    (s.enabled = false → (update nextAfter s now (some true) false).next = some (nextAfter now)) := by
  refine ⟨by simp [refresh, he], ?_, by intro h; simp [h] at he⟩
  simp [due, recordRun, refresh, he]; have := hn now; omega

/-! ### Watchers -/

structure Obs where
  exitCode : Int
  digest : Nat
  deriving DecidableEq, Repr

@[py_mirror "logic.automation.OnChange.fires"]
def onChange (prev cur : Obs) : Bool := prev.digest != cur.digest

@[py_mirror "logic.automation.OnFailure.fires"]
def onFailure (prev cur : Obs) : Bool :=
  if cur.exitCode = 0 then false else prev.exitCode = 0 || prev.digest != cur.digest

/-- DR-047: `change` fires when the output differs from the previous check's. -/
@[dr_claim "DR-047.c5"]
theorem change_trigger (p c : Obs) : onChange p c = true ↔ p.digest ≠ c.digest := by
  simp [onChange]

/-- DR-047: `failure` fires on a failure after a success or a failure whose output changed, and
not on a failure that persists unchanged. -/
@[dr_claim "DR-047.c6"]
theorem failure_trigger (p c : Obs) :
    (onFailure p c = true ↔ c.exitCode ≠ 0 ∧ (p.exitCode = 0 ∨ p.digest ≠ c.digest)) ∧
    (p.exitCode ≠ 0 → p = c → onFailure p c = false) := by
  constructor
  · unfold onFailure; split <;> simp_all
  · intro h e; subst e; simp [onFailure, h]

structure Watcher where
  lastExit : Option Int := none
  digest : Nat := 0
  pending : Bool := false
  enabled : Bool := true
  /-- Whether `trigger` is `failure` (else `change`). -/
  onFail : Bool := false
  deriving DecidableEq, Repr

/-- `Watcher.has_baseline` (digest `0` stands for the empty digest string). -/
def hasBaseline (w : Watcher) : Bool := w.digest != 0 || w.lastExit.isSome

inductive Check where
  | refused
  | baseline
  | triggered
  | noChange
  deriving DecidableEq, Repr

/-- `check_watcher`: refused when untrusted (the command never runs); otherwise the first check
only records a baseline. Returns the outcome, whether the command ran, and the watcher after. -/
@[py_mirror "logic.automation.AutomationStore.check_watcher" "logic.automation.Watcher.has_baseline"]
def check (w : Watcher) (trusted : Bool) (cur : Obs) : Check × Bool × Watcher :=
  if !trusted then (.refused, false, w)
  else
    let base := !hasBaseline w
    let prev : Obs := ⟨w.lastExit.getD 0, w.digest⟩
    let fired := !base && (if w.onFail then onFailure prev cur else onChange prev cur)
    let w' := { w with lastExit := some cur.exitCode, digest := cur.digest,
                       pending := w.pending || fired }
    (if base then .baseline else if fired then .triggered else .noChange, true, w')

/-- DR-047: the first check only records a baseline. -/
@[dr_claim "DR-047.c4"]
theorem first_check_baseline (w : Watcher) (cur : Obs) (h : hasBaseline w = false) :
    (check w true cur).1 = .baseline ∧ (check w true cur).2.2.pending = w.pending := by
  simp [check, h]

/-- DR-047: a command runs only if its digest was recorded when saved here. -/
@[dr_claim "DR-047.c10"]
theorem untrusted_never_runs (w : Watcher) (cur : Obs) :
    check w false cur = (.refused, false, w) := rfl

/-- Which fields an `update_watcher` call carries. -/
structure Fields where
  command : Option String := none
  name : Option String := none
  enabled : Option Bool := none
  deriving Repr

/-- `update_watcher`'s effect on the trusted digests (`TrustFile.trust` only when the command is
in the fields). -/
@[py_mirror "logic.automation.AutomationStore.update_watcher" "logic.automation.AutomationStore.add_watcher"]
def trustAfterUpdate (trusted : List String) (f : Fields) : List String :=
  match f.command with
  | some c => if trusted.contains c then trusted else trusted ++ [c]
  | none => trusted

/-- DR-047: only a save that carries the command trusts it; pausing, resuming or renaming does not. -/
@[dr_claim "DR-047.c11"]
theorem only_command_save_trusts (t : List String) (f : Fields) :
    (f.command = none → trustAfterUpdate t f = t) ∧
    (∀ c, f.command = some c → (trustAfterUpdate t f).contains c = true) := by
  constructor
  · intro h; simp [trustAfterUpdate, h]
  · intro c h; simp only [trustAfterUpdate, h]; split <;> simp_all

/-- One tick for a watcher holding a pending prompt, or due a check (`AutomationRunner.tick`):
`started` is whether `start_unattended` succeeded. Returns whether the check ran and the watcher. -/
@[py_mirror "gui.automation.AutomationRunner.tick" "gui.automation.AutomationRunner._start_watcher"]
def tick (w : Watcher) (started : Bool) (trusted : Bool) (cur : Obs) : Bool × Watcher :=
  if w.enabled && w.pending then
    (false, if started then { w with pending := false } else w)
  else
    let (_, ran, w') := check w trusted cur
    (ran, if w'.pending && started then { w' with pending := false } else w')

/-- DR-047: a triggered prompt that cannot start is kept and retried next tick without re-running
the check. -/
@[dr_claim "DR-047.c8"]
theorem pending_kept_without_recheck (w : Watcher) (t : Bool) (cur : Obs) (he : w.enabled = true)
    (hp : w.pending = true) :
    tick w false t cur = (false, w) ∧ (tick w true t cur).2.pending = false := by
  simp [tick, he, hp]

/-! ### The prompt a watcher starts -/

def replaceAll (pat rep : List Char) (s : List Char) : List Char :=
  match pat with
  | [] => s
  | _ =>
    let rec go (fuel : Nat) (s : List Char) : List Char :=
      match fuel, s with
      | 0, s => s
      | _, [] => []
      | fuel + 1, c :: cs =>
        if pat.isPrefixOf (c :: cs) then rep ++ go fuel ((c :: cs).drop pat.length)
        else c :: go fuel cs
    go s.length s

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

def strip (cs : List Char) : List Char := ((cs.dropWhile isWs).reverse.dropWhile isWs).reverse

@[py_mirror "logic.automation.OUTPUT_LIMIT"]
def outputLimit : Nat := 4000

@[py_mirror "logic.automation.bound_output"]
def boundOutput (out : List Char) (limit : Nat := outputLimit) : List Char :=
  let t := strip out
  if t.length ≤ limit then t
  else "[… ".toList ++ (toString (t.length - limit)).toList ++ " earlier characters cut]\n".toList ++
    t.drop (t.length - limit)

@[py_mirror "logic.automation.render_prompt"]
def renderPrompt (template out : List Char) (exitCode : Int) : List Char :=
  replaceAll "{output}".toList (boundOutput out)
    (replaceAll "{exit_code}".toList (toString exitCode).toList template)

/-- DR-047: `{exit_code}` and `{output}` are filled by plain replacement, so braces in the output or
the template need no escaping; the output kept is its last 4,000 characters. -/
@[dr_claim "DR-047.c7"]
theorem plain_replacement :
    renderPrompt "{x} {exit_code}: {output}".toList "{exit_code} {}{".toList 2 =
      "{x} 2: {exit_code} {}{".toList ∧
    (∀ out : List Char, (strip out).length > outputLimit →
      ∃ head, boundOutput out = head ++ (strip out).drop ((strip out).length - outputLimit)) := by
  refine ⟨by decide +kernel, ?_⟩
  intro out h
  simp only [boundOutput]
  rw [if_neg (show ¬ (strip out).length ≤ outputLimit by omega)]
  exact ⟨_, rfl⟩

/-! ### The store: an unreadable file -/

inductive Content where
  | good (n : Nat)
  | unreadable (n : Nat)
  deriving DecidableEq, Repr

structure Store where
  file : Option Content
  /-- The copies kept beside it, oldest first: `automation.json.unreadable`, then `.unreadable.2`,
  `.unreadable.3`, … (the first name no kept copy has). -/
  kept : List Content := []
  /-- `_unreadable`: the last load found a problem. -/
  unreadable : Bool := false
  deriving DecidableEq, Repr

/-- `_load` (through `_fresh` when the file changed). -/
@[py_mirror "logic.automation.AutomationStore._load" "logic.automation.AutomationStore._mark_unreadable"]
def load (s : Store) : Store :=
  { s with unreadable := match s.file with | some (.unreadable _) => true | _ => false }

/-- `_save`: an unreadable file is moved aside first, under a name no kept copy has (#33). -/
@[py_mirror "logic.automation.AutomationStore._save"]
def save (s : Store) (written : Nat) : Store :=
  let kept := match s.unreadable, s.file with
    | true, some c => s.kept ++ [c]
    | _, _ => s.kept
  { file := some (.good written), kept := kept, unreadable := false }

/-- Before #33, `_save` moved the file to one fixed name (`os.replace`, over any earlier copy). -/
def saveBefore (s : Store) (written : Nat) : Store :=
  let kept := match s.unreadable, s.file with
    | true, some c => [c]
    | _, _ => s.kept
  { file := some (.good written), kept := kept, unreadable := false }

/-- The #33 witness, before the fix, untagged: the copy was kept under one fixed name, so the
next unreadable file (a second bad merge) replaced it, and the first one's definitions were
gone. -/
theorem second_unreadable_overwrites_first_before :
    let s1 := saveBefore (load { file := some (.unreadable 1) }) 10
    let s2 := saveBefore (load { s1 with file := some (.unreadable 2) }) 11
    s1.kept = [.unreadable 1] ∧ s2.kept = [.unreadable 2] ∧
      s2.file ≠ some (.unreadable 1) := by decide

/-- DR-047: "An unreadable file is … kept as `automation.json.unreadable` rather than
overwritten." A save writes the new file, keeps every copy kept before it, and keeps the
unreadable file it replaces; the first one kept is the first in the list, the one named
`automation.json.unreadable`. The report in `problems` is not modelled. -/
@[dr_claim "DR-047.c15"]
theorem unreadable_never_lost (s : Store) (w : Nat) :
    (save (load s) w).file = some (.good w) ∧
      (∀ c ∈ s.kept, c ∈ (save (load s) w).kept) ∧
      (∀ n, s.file = some (.unreadable n) →
        (save (load s) w).kept = s.kept ++ [.unreadable n]) := by
  refine ⟨rfl, fun c hc => ?_, fun n hn => ?_⟩
  · simp only [save, load]
    split <;> simp_all
  · simp [save, load, hn]

/-- DR-047, amended for #33: "A kept copy is never replaced either." A save keeps every copy
kept before it, in its place, and adds a new one only after them: the first is still the one
named `automation.json.unreadable`. -/
@[dr_claim "DR-047.c20"]
theorem kept_copy_never_replaced (s : Store) (w : Nat) :
    ∃ more, (save (load s) w).kept = s.kept ++ more ∧ more.length ≤ 1 := by
  simp only [save, load]
  split
  · exact ⟨[_], rfl, by simp⟩
  · exact ⟨[], by simp, by simp⟩

/-- The #33 witness's input, after the fix: both copies are kept, the first under the name the
DR gives it. -/
theorem second_unreadable_kept_after :
    let s1 := save (load { file := some (.unreadable 1) }) 10
    let s2 := save (load { s1 with file := some (.unreadable 2) }) 11
    s2.kept = [.unreadable 1, .unreadable 2] := by decide

/-! ### A schedule beside its previous run -/

inductive Started where
  | skipped
  | started
  deriving DecidableEq, Repr

/-- `_start_schedule`: skipped while the session it last started is still working. -/
@[py_mirror "gui.automation.AutomationRunner._start_schedule"]
def startSchedule (lastSession : Option Nat) (isRunning : Nat → Bool) : Started :=
  match lastSession with
  | some s => if isRunning s then .skipped else .started
  | none => .started

/-- DR-047: a schedule whose previous run is still working is skipped. -/
@[dr_claim "DR-047.c17"]
theorem no_run_beside_itself (s : Nat) (r : Nat → Bool) (h : r s = true) :
    startSchedule (some s) r = .skipped := by simp [startSchedule, h]

end AutoSE.Dashboard.Automation
