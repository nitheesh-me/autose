/-
Background commands (`src/logic/common/processes.py`, `tools/shell.py`, `tools/background.py`,
`allowances.offer_for`, the bridge's Terminals actions; DR-062, DR-064).

* `background_form` on characters (the trailing-`&` regex and the leading `nohup`);
* `run_command`'s dispatch, with the workspace check and the manager as inputs;
* one process's output tail (`_feed`, `_append`, `output`), over text without `\r`;
* the manager's list (`start`, `clear`, `stop_all`), with whether each process is `alive`;
* `_tell_end_if_owed`; the addresses kept (`_append`'s links), given what the regex found;
* who started a process (`started_by`, the person's `{"by": "person"}`), and "Run again".
-/
import AutoSEModel.Trace
import AutoSEModel.Allowance

namespace AutoSE.Dashboard.Processes

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

def rstrip (cs : List Char) : List Char := (cs.reverse.dropWhile isWs).reverse
def strip (cs : List Char) : List Char := rstrip (cs.dropWhile isWs)

/-- `_LEADING_NOHUP.sub("", s, count=1)`: `^\s*nohup\s+`. -/
def dropNohup (cs : List Char) : List Char :=
  let t := cs.dropWhile isWs
  match t with
  | 'n' :: 'o' :: 'h' :: 'u' :: 'p' :: c :: rest => if isWs c then rest.dropWhile isWs else cs
  | _ => cs

/-- `background_form(command)`. -/
@[py_mirror "logic.common.processes.background_form"]
def bgForm (cs : List Char) : Option (List Char) :=
  let t := rstrip cs
  match t.reverse with
  | '&' :: before =>
    let lone := match before with
      | p :: _ => !(p == '&' || p == '>' || p == '|' || p == '\\')
      | [] => true
    if !lone then none
    else
      let s := strip (dropNohup (rstrip before.reverse))
      if s.isEmpty then none else some s
  | _ => none

/-- DR-062: only a trailing lone `&` counts: `a & b` is an ordinary command, and in `a; b &` the
whole line goes to the background. -/
@[dr_claim "DR-062.c6"]
theorem only_trailing_ampersand :
    bgForm "a & b".toList = none ∧ bgForm "a; b &".toList = some "a; b".toList ∧
    bgForm "make 2>&1".toList = none ∧ bgForm "a &&".toList = none := by decide +kernel

inductive Run where
  | refusedEscape
  | refusedCwd
  | refusedNoManager
  | background (command : List Char)
  | foreground
  deriving DecidableEq, Repr

/-- `run_command`: the workspace checks on the command as written, then the cwd, then the
background decision; without a manager a background command is refused. -/
@[py_mirror "logic.common.tools.shell.run_command"]
def runCommand (cmd : List Char) (escapes cwdOk background hasManager : Bool) : Run :=
  if escapes then .refusedEscape
  else if !cwdOk then .refusedCwd
  else match bgForm cmd with
    | some k => if hasManager then .background k else .refusedNoManager
    | none =>
      if background then (if hasManager then .background (strip cmd) else .refusedNoManager)
      else .foreground

/-- DR-062: a command ending in a lone `&` (optionally starting with `nohup`), or any command with
`background: true`, is kept running by the manager. -/
@[dr_claim "DR-062.c5"]
theorem background_when_asked (cmd : List Char) (b : Bool) (hb : bgForm cmd ≠ none ∨ b = true) :
    ∃ k, runCommand cmd false true b true = .background k := by
  unfold runCommand
  cases h : bgForm cmd with
  | some k => exact ⟨k, by simp⟩
  | none => rcases hb with hb | hb
            · exact absurd h hb
            · exact ⟨strip cmd, by simp [hb]⟩

theorem nohup_dropped : bgForm "nohup npm run dev &".toList = some "npm run dev".toList := by
  decide +kernel

/-- DR-062: the workspace checks run first, on the command as written; without a manager a
background command is refused; a plain command behaves as before. -/
@[dr_claim "DR-062.c7"]
theorem checks_first (cmd : List Char) (c b m : Bool) :
    runCommand cmd true c b m = .refusedEscape ∧
    (bgForm cmd ≠ none → runCommand cmd false true b false = .refusedNoManager) ∧
    (bgForm cmd = none → runCommand cmd false true false m = .foreground) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h; unfold runCommand; cases hk : bgForm cmd <;> simp_all
  · intro h; simp [runCommand, h]

/-! ### What an allowance judges (DR-048 rules, via `Allowance.patternFrom`) -/

/-- What may follow a `$` the shell expands (GHSA-h364-hrpq-qcrq). -/
def expands (c : Char) : Bool :=
  (c.isAlphanum && c.toNat < 128) || "({_@*#?$!'\"-".toList.contains c

/-- `_SHELL_SYNTAX`: chaining, piping, redirecting, substituting, backgrounding, expanding. -/
def hasSyntax : List Char → Bool
  | [] => false
  | '$' :: c :: rest => expands c || hasSyntax (c :: rest)
  | c :: rest => ";&|<>`\n\r".toList.contains c || hasSyntax rest

def wordsOf (cs : List Char) : List String :=
  ((cs.splitOn ' ').filter (!·.isEmpty)).map String.ofList

/-- `offer_for` for `run_command`, on a single command (no chain): the pattern a standing yes
would cover, judged on `background_form(command) or command`. -/
@[py_mirror "logic.common.allowances.offer_for"]
def offer (cmd : List Char) : Option (List String) :=
  let judged := (bgForm cmd).getD cmd
  if hasSyntax judged then none else Allowance.patternFrom (wordsOf judged)

/-- `allowance_for_rule("run_command", pattern)`: accepted only when the rule is exactly the
words a card would offer. -/
@[py_mirror "logic.common.allowances.allowance_for_rule"]
def ruleAccepted (rule : List Char) : Bool :=
  match offer rule with
  | some p => p == wordsOf rule
  | none => false

/-- What actually runs for an approved `run_command` that goes to the background. -/
def runs (cmd : List Char) : List Char := (bgForm cmd).getD (strip cmd)

/-- DR-062: an allowance judges the command without its trailing `&` and leading `nohup` —
exactly what the manager runs — so `npm run dev &` is covered by `npm run dev`. -/
@[dr_claim "DR-062.c10"]
theorem judged_as_run (cmd : List Char) (k : List Char) (h : bgForm cmd = some k) :
    runs cmd = k ∧ offer cmd = (if hasSyntax k then none else Allowance.patternFrom (wordsOf k)) := by
  simp [runs, offer, h]

theorem npm_dev_covered : offer "npm run dev &".toList = offer "npm run dev".toList ∧
    offer "npm run dev".toList ≠ none := by decide +kernel

/-- DR-062: what DR-048/050/052 refuse is still refused (`rm … &`, a redirect, a `&` in the
middle), and a hand-written rule names the command without the `&`. -/
@[dr_claim "DR-062.c11"]
theorem still_refused :
    offer "rm -rf build &".toList = none ∧ offer "make > log &".toList = none ∧
    offer "a & b".toList = none ∧
    ruleAccepted "npm run dev &".toList = false ∧ ruleAccepted "npm run dev".toList = true := by
  decide +kernel

/-! ### One process's output -/

structure Out where
  lines : List (List Char) := []
  total : Nat := 0
  partial_ : List Char := []
  deriving DecidableEq, Repr

/-- `MAX_OUTPUT_LINES`, `_MAX_LINE_CHARS`. -/
@[py_mirror "logic.common.processes.MAX_OUTPUT_LINES"]
def maxOutputLines : Nat := 2000
def maxLineChars : Nat := 4000

def keepLast (n : Nat) (xs : List (List Char)) : List (List Char) := xs.drop (xs.length - max 1 n)

/-- `_append` (the links aside). -/
@[py_mirror "logic.common.processes.BackgroundProcess._append"]
def append (maxLines : Nat) (o : Out) (line : List Char) : Out :=
  let line := if line.length > maxLineChars then line.take maxLineChars ++ " …".toList else line
  { o with lines := keepLast maxLines (o.lines ++ [line]), total := o.total + 1 }

def splitNl (cs : List Char) : List (List Char) := cs.splitOn '\n'

/-- `_feed(text)` for text without carriage returns. -/
@[py_mirror "logic.common.processes.BackgroundProcess._feed"]
def feed (maxLines : Nat) (o : Out) (text : List Char) : Out :=
  if text.isEmpty then o
  else
    let parts := splitNl (o.partial_ ++ text)
    let complete := parts.dropLast
    let rest := parts.getLast?.getD []
    let o := complete.foldl (append maxLines) o
    { o with partial_ := rest.drop (rest.length - maxLineChars) }

structure Slice where
  lines : List (List Char)
  start : Nat
  cursor : Nat
  skipped : Nat
  partial_ : List Char
  deriving DecidableEq, Repr

/-- `output(since)` (since ≥ 0 here: the bridge passes `_int_or_zero`, the tool clamps). -/
@[py_mirror "logic.common.processes.BackgroundProcess.output"]
def output (o : Out) (since : Nat) : Slice :=
  let first := o.total - o.lines.length
  let since := min since o.total
  let start := max since first
  { lines := o.lines.drop (start - first), start := start, cursor := o.total,
    skipped := start - since, partial_ := o.partial_ }

theorem keepLast_len (n : Nat) (xs : List (List Char)) : (keepLast n xs).length ≤ max 1 n := by
  simp [keepLast]; omega

theorem append_len (m : Nat) (o : Out) (l : List Char) : (append m o l).lines.length ≤ max 1 m :=
  keepLast_len _ _

theorem foldl_append_len (m : Nat) (ls : List (List Char)) :
    ∀ o : Out, o.lines.length ≤ max 1 m → (ls.foldl (append m) o).lines.length ≤ max 1 m := by
  induction ls with
  | nil => intro o h; exact h
  | cons l ls ih => intro o _; exact ih _ (append_len m o l)

/-- DR-062: the last 2,000 lines are kept, readable again from a cursor; the cursor counts whole
lines only, so a line still being written is shown (`partial`) but not counted. -/
@[dr_claim "DR-062.c1"]
theorem output_tail (o : Out) (text : List Char) (since : Nat)
    (hl : o.lines.length ≤ maxOutputLines) (ht : o.lines.length ≤ o.total) :
    (feed maxOutputLines o text).lines.length ≤ maxOutputLines ∧
    (output o since).cursor = o.total ∧
    (output o o.total).lines = [] ∧
    (output o since).partial_ = o.partial_ := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · unfold feed; split
    · exact hl
    · have hm : max 1 maxOutputLines = maxOutputLines := by decide
      have := foldl_append_len maxOutputLines (splitNl (o.partial_ ++ text)).dropLast o (by omega)
      simp only at this ⊢; omega
  · simp only [output, Nat.min_self]
    have : max o.total (o.total - o.lines.length) - (o.total - o.lines.length) = o.lines.length := by
      omega
    rw [this]; simp

/-! ### The manager's list -/

structure Proc where
  id : Nat
  /-- The command itself still runs. -/
  running : Bool
  /-- It, or what it left in its group holding the output, may still run (`alive`). -/
  alive : Bool
  deriving DecidableEq, Repr

structure Manager where
  procs : List Proc := []
  closed : Bool := false
  deriving DecidableEq, Repr

@[py_mirror "logic.common.processes.MAX_RUNNING_PER_SESSION"]
def maxRunning : Nat := 8

/-- `start`: refused after close and at eight `alive` processes. -/
@[py_mirror "logic.common.processes.ProcessManager.start" "logic.common.processes.ProcessManager.running"]
def start (m : Manager) (id : Nat) : Except String Manager :=
  if m.closed then .error "closed"
  else if (m.procs.filter (·.alive)).length ≥ maxRunning then .error "limit"
  else .ok { m with procs := m.procs ++ [⟨id, true, true⟩] }

@[py_mirror "logic.common.processes.ProcessManager.clear"]
def clear (m : Manager) (id : Nat) : Except String Manager :=
  match m.procs.find? (·.id == id) with
  | none => .error "unknown"
  | some p =>
    if p.running then .error "running"
    else if p.alive then .error "left running"
    else .ok { m with procs := m.procs.filter (·.id != id) }

/-- `stop_all` / `_close`: no more starts; every listed process is signalled. -/
@[py_mirror "logic.common.processes.ProcessManager.stop_all" "logic.session.Session.close"]
def stopAll (m : Manager) : Manager × List Nat := ({ m with closed := true }, m.procs.map (·.id))

/-- DR-062: one session may have eight running at once. -/
@[dr_claim "DR-062.c3"]
theorem at_most_eight (m : Manager) (id : Nat) (m' : Manager) (h : start m id = .ok m') :
    (m.procs.filter (·.alive)).length < maxRunning ∧ maxRunning = 8 := by
  unfold start at h; split at h; · cases h
  split at h; · cases h
  exact ⟨by omega, rfl⟩

/-- DR-062: a command that exited but left something running in its group counts against the
eight, and cannot be cleared until that has been stopped. -/
@[dr_claim "DR-062.c4"]
theorem leftovers_count (m : Manager) (id : Nat) (p : Proc) (hp : m.procs.find? (·.id == id) = some p)
    (ha : p.alive = true) :
    (∀ m', clear m id = .ok m' → False) ∧
    ((m.procs.filter (·.alive)).length ≥ maxRunning → ∀ n, (start m n).toBool = false) := by
  constructor
  · intro m' h; unfold clear at h; rw [hp] at h; simp only [ha] at h
    split at h <;> cases h
  · intro hl n; unfold start; split
    · rfl
    · simp [hl, Except.toBool]

/-- DR-062: `Session.close` stops everything the session started, and refuses any background
command after it. -/
@[dr_claim "DR-062.c12"]
theorem close_stops_all (m : Manager) (n : Nat) :
    (stopAll m).2 = m.procs.map (·.id) ∧ start (stopAll m).1 n = .error "closed" := by
  simp [stopAll, start]

/-- `stop_process(process_id)`: only a process of this manager can be found and stopped. -/
@[py_mirror "logic.common.tools.background.stop_process"]
def stopProcess (m : Manager) (id : Nat) : Except String Nat :=
  match m.procs.find? (·.id == id) with
  | some p => .ok p.id
  | none => .error "unknown"

/-- The approval-gated tools (`APPROVAL_REQUIRED_TOOLS`). -/
@[py_mirror "logic.common.approval.APPROVAL_REQUIRED_TOOLS"]
def gated : List String := ["run_command", "web_search", "fetch_url"]

/-- DR-062: neither `process_output` nor `stop_process` needs approval, and stopping reaches only
a process this session's manager started. -/
@[dr_claim "DR-062.c8"]
theorem output_and_stop_ungated (m : Manager) (id n : Nat) (h : stopProcess m id = .ok n) :
    "process_output" ∉ gated ∧ "stop_process" ∉ gated ∧ ∃ p ∈ m.procs, p.id = n := by
  refine ⟨by decide, by decide, ?_⟩
  unfold stopProcess at h; split at h
  · rename_i p hp; cases h; exact ⟨p, List.mem_of_find?_eq_some hp, rfl⟩
  · cases h

/-! ### `process_ended`, once -/

structure EndSt where
  leftRunning : Bool
  told : Bool := false
  exited : Bool
  drained : Bool
  deriving DecidableEq, Repr

@[py_mirror "logic.common.processes.BackgroundProcess._tell_end_if_owed"]
def tellEnd (s : EndSt) : Bool × EndSt :=
  let owed := s.leftRunning && !s.told && s.exited && s.drained
  (owed, if owed then { s with told := true } else s)

/-- The events the manager emits through the session's sink (`ProcessManager._emit` calls). -/
@[py_mirror "logic.common.processes.ProcessManager._emit"]
def events : List String := ["process_started", "process_exited", "process_ended", "process_cleared"]

/-- DR-062: the manager emits `process_started`, `process_exited`, `process_ended` (once, when what
an exited command left running has gone too) and `process_cleared`. -/
@[dr_claim "DR-062.c15"]
theorem ended_told_once (s : EndSt) :
    events = ["process_started", "process_exited", "process_ended", "process_cleared"] ∧
    ((tellEnd s).1 = true → s.leftRunning = true ∧ (tellEnd (tellEnd s).2).1 = false) := by
  refine ⟨rfl, ?_⟩
  intro h
  cases hl : s.leftRunning <;> cases ht : s.told <;> cases he : s.exited <;> cases hd : s.drained <;>
    simp_all [tellEnd]

/-! ### Addresses a command printed (DR-064) -/

def MAX_LINKS : Nat := 3

def stripPunct (cs : List Char) : List Char :=
  (cs.reverse.dropWhile (fun c => c == '.' || c == ',' || c == ';' || c == ':')).reverse

/-- `_ANY_HOST.sub(r"\1localhost", link)`. -/
def anyHostToLocal (cs : List Char) : List Char :=
  let fix (scheme : List Char) (rest : List Char) : List Char :=
    if "0.0.0.0".toList.isPrefixOf rest then scheme ++ "localhost".toList ++ rest.drop 7
    else if "[::]".toList.isPrefixOf rest then scheme ++ "localhost".toList ++ rest.drop 4
    else if "[::1]".toList.isPrefixOf rest then scheme ++ "localhost".toList ++ rest.drop 5
    else scheme ++ rest
  if "http://".toList.isPrefixOf cs then fix "http://".toList (cs.drop 7)
  else if "https://".toList.isPrefixOf cs then fix "https://".toList (cs.drop 8)
  else cs

/-- The links part of `_append`: `found` is what `_LOCAL_ADDRESS.findall(line)` returned. -/
@[py_mirror "logic.common.processes.BackgroundProcess._append"]
def addLinks (links : List (List Char)) (hasScheme : Bool) (found : List (List Char)) :
    List (List Char) :=
  if links.length < MAX_LINKS && hasScheme then
    found.foldl (fun ls f =>
      let link := anyHostToLocal (stripPunct f)
      if !ls.contains link && ls.length < MAX_LINKS then ls ++ [link] else ls) links
  else links

theorem addLinks_le (links : List (List Char)) (b : Bool) (found : List (List Char))
    (h : links.length ≤ MAX_LINKS) : (addLinks links b found).length ≤ MAX_LINKS := by
  unfold addLinks; split
  · revert h; generalize links = ls; intro h
    induction found generalizing ls with
    | nil => exact h
    | cons f fs ih =>
      simp only [List.foldl_cons]
      apply ih
      split
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; simp; omega
      · exact h
  · exact h

/-- DR-064: the loopback addresses a command prints are kept, up to three, first seen first, with
the "every address" hosts written as `localhost`. -/
@[dr_claim "DR-064.c2"]
theorem links_kept :
    addLinks [] true ["http://0.0.0.0:8000/".toList, "http://127.0.0.1:5173".toList] =
      ["http://localhost:8000/".toList, "http://127.0.0.1:5173".toList] ∧
    addLinks ["a".toList, "b".toList] true ["c".toList, "d".toList] =
      ["a".toList, "b".toList, "c".toList] ∧
    addLinks ["a".toList] true ["a".toList, "b.".toList] = ["a".toList, "b".toList] := by
  decide +kernel

/-! ### Who started it (DR-064) -/

abbrev Origin := List (String × String)

def person (againOf : Option String) : Origin :=
  [("by", "person")] ++ (match againOf with | some p => [("again_of", p)] | none => [])

/-- `start(..., origin=)`: the caller's origin, else the one set by `started_by` for the turn. -/
@[py_mirror "logic.common.processes.ProcessManager.started_by"]
def originOf (param : Option Origin) (turnDefault : Origin) : Origin := param.getD turnDefault

/-- DR-064: the session sets who starts what for the length of each turn; a person is
`{"by": "person"}`, plus `again_of` when it was run again. -/
@[dr_claim "DR-064.c1"]
theorem origins (d : Origin) (p : String) :
    originOf none d = d ∧ originOf (some (person none)) d = [("by", "person")] ∧
    originOf (some (person (some p))) d = [("by", "person"), ("again_of", p)] := by
  simp [originOf, person]

/-- `start_process` / `_start_for_person`: what is started, by whom, and whether anyone is asked. -/
@[py_mirror "gui.bridge.SessionBridge.start_process" "gui.bridge.SessionBridge._start_for_person"]
def startForPerson (typed : List Char) : Option (List Char × Origin × Bool) :=
  let text := strip typed
  if text.isEmpty then none
  else some ((bgForm text).getD text, person none, false)

/-- DR-064: `start` runs the command as typed, as the person, without asking; a trailing `&` is
accepted and dropped. -/
@[dr_claim "DR-064.c7"]
theorem person_start :
    startForPerson "npm run dev &".toList = some ("npm run dev".toList, [("by", "person")], false) ∧
    startForPerson "  python3 -m http.server 8000 ".toList =
      some ("python3 -m http.server 8000".toList, [("by", "person")], false) := by
  decide +kernel

/-- "Run again" (`process_action("again", id)`): refused while alive; else a new process as the
person with `again_of`, and the old row cleared. -/
@[py_mirror "gui.bridge.SessionBridge.process_action"]
def again (m : Manager) (old : Proc) (fresh : Nat) : Except Nat (Manager × Origin) :=
  if old.alive then .error 409
  else match start m fresh with
    | .error _ => .error 409
    | .ok m' => .ok ({ m' with procs := m'.procs.filter (·.id != old.id) }, person (some (toString old.id)))

/-- DR-064: Run again starts a finished command anew, as the person, and clears the old row; a
command still running must be stopped first. -/
@[dr_claim "DR-064.c8"]
theorem run_again (m : Manager) (old : Proc) (fresh : Nat) (hne : fresh ≠ old.id) :
    (old.alive = true → again m old fresh = .error 409) ∧
    (∀ m' o, again m old fresh = .ok (m', o) →
      old.id ∉ m'.procs.map (·.id) ∧ fresh ∈ m'.procs.map (·.id) ∧ o.head? = some ("by", "person")) := by
  constructor
  · intro h; simp [again, h]
  · intro m' o h
    unfold again at h; split at h; · cases h
    split at h; · cases h
    rename_i m1 hs
    cases h
    unfold start at hs; split at hs; · cases hs
    split at hs; · cases hs
    cases hs
    refine ⟨by simp, ?_, by simp [person]⟩
    simp; exact Or.inr ⟨_, ⟨rfl, hne⟩, rfl⟩

end AutoSE.Dashboard.Processes
