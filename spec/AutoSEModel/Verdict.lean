/-
The requirements ledger and the derived verdict: `src/logic/requirements.py`
(`require_same_ids`, `unverified_ids`) and `src/logic/workflows/verdict.py`
(`derive_verdict`, `_read_verdict_line`, `_resolve_target`).

Text is abstracted to the level the code's regexes actually decide on:
* a ledger item is `(id, description, status)`;
* the rest of a `VERDICT:` line is a list of words. `_TARGET` is anchored to the stage slot
  (#2): only the *first* word can name a stage (case-insensitively; the punctuation and markdown
  `_TARGET` skips around it is below this abstraction). The feedback is everything after it, or
  the whole rest when the first word is not a stage. A word such as `execution` is not a target
  word.
-/
import AutoSEModel.Trace

namespace AutoSE

inductive Status where
  | notStarted | implemented | inProgress | blocked | verified | failed | unverified
  deriving DecidableEq, Repr

structure Req where
  id : String
  description : String
  status : Status
  deriving DecidableEq, Repr

inductive Stage where
  | design | plan | execute | validate
  deriving DecidableEq, Repr, Inhabited

/-- `unverified_ids`: every requirement whose status is not `Verified`, in order. -/
@[py_mirror "logic.requirements.unverified_ids"]
def unverifiedIds (rs : List Req) : List String :=
  (rs.filter (·.status != .verified)).map (·.id)

/-- `require_same_ids`: the ID *sets* agree. Descriptions are not compared. -/
@[py_mirror "logic.requirements.require_same_ids"]
def sameIds (expected actual : List Req) : Bool :=
  expected.all (fun e => actual.any (·.id == e.id)) &&
  actual.all (fun a => expected.any (·.id == a.id))

/-! ### The verdict line -/

/-- A word of the verdict line's `rest`, after the `PASS`/`FAIL` keyword. -/
abbrev Word := String

/-- `_TARGET` (`re.IGNORECASE`): which loopback stage a word names, if any. -/
def targetWord (w : Word) : Option Stage :=
  match String.ofList (w.toList.map Char.toLower) with
  | "design" => some .design
  | "plan" => some .plan
  | "execute" => some .execute
  | _ => none

/-- `_read_verdict_line` on the last `VERDICT:` line: `(claimed_pass, target, feedback)`.
`none` means there was no verdict line. Only a `FAIL` line has a stage slot: after `PASS`
every word is what the validator said. -/
@[py_mirror "logic.workflows.verdict._read_verdict_line"]
def readVerdictLine : Option (Bool × List Word) → Option Bool × Option Stage × List Word
  | none => (none, none, [])
  | some (true, ws) => (some true, none, ws)
  | some (false, []) => (some false, none, [])
  | some (false, w :: ws) =>
    match targetWord w with
    | some s => (some false, some s, ws)
    | none => (some false, none, w :: ws)

/-- `_resolve_target`: the stated stage if the workflow has it, else `execute` if present,
else the first available stage. -/
@[py_mirror "logic.workflows.verdict._resolve_target"]
def resolveTarget (stated : Option Stage) (available : List Stage) : Stage :=
  match stated with
  | some s => if s ∈ available then s
              else if Stage.execute ∈ available then .execute else available.headD .execute
  | none => if Stage.execute ∈ available then .execute else available.headD .execute

/-- The parts of `Verdict` the runner acts on. Feedback is the validator's own words, or (with
anything unmet) the runner's message naming the unmet IDs, followed by what the validator said.
`recheck` is the runner's message to a pass run again (`staged._recheck`): the IDs to check,
then the reason an explicit `FAIL` gave, if any (#7). -/
inductive Feedback where
  | stated (words : List Word)
  | unmetIds (ids : List String) (said : List Word)
  | rejected
  | noVerdictLine
  | recheck (ids : List String) (reason : List Word)
  deriving DecidableEq, Repr

/-- The runner's decision about a validation round (`Verdict`).
py_state logic.workflows.verdict.Verdict: passed=passed, target=target, unchecked_only=uncheckedOnly -/
structure Verdict where
  passed : Bool
  target : Stage
  feedback : Feedback
  unmet : List String
  overridden : Bool
  uncheckedOnly : Bool
  /-- `Verdict.reason`: what the validator wrote after an explicit `FAIL` while requirements
  were unmet (#7); empty otherwise. -/
  reason : List Word := []
  deriving DecidableEq, Repr

/-- A stage's name, as the runner writes it. -/
def Stage.name : Stage → String
  | .design => "design" | .plan => "plan" | .execute => "execute" | .validate => "validate"

/-- `Verdict.describe`: the one-line summary the trace and the terminal show. -/
@[py_mirror "logic.workflows.verdict.Verdict.describe"]
def Verdict.describe (v : Verdict) : String :=
  if v.passed then "passed"
  else if v.overridden then "claimed pass overridden — unverified: " ++ ", ".intercalate v.unmet
  else "sent back to " ++ v.target.name

/-- `derive_verdict`. -/
@[py_mirror "logic.workflows.verdict.derive_verdict"]
def deriveVerdict (line : Option (Bool × List Word)) (rs : List Req)
    (available : List Stage := [.design, .plan, .execute]) : Verdict :=
  let unmet := unverifiedIds rs
  let (claimed, stated, said) := readVerdictLine line
  let target := resolveTarget stated available
  let mk (passed : Bool) (fb : Feedback) (over unchecked : Bool := false) : Verdict :=
    { passed, target, feedback := fb, unmet := if passed then [] else unmet,
      overridden := over, uncheckedOnly := unchecked }
  if !unmet.isEmpty then
    -- `"These requirements are not verified: <ids>." + " The validator said: <words>"`
    { mk false (.unmetIds unmet said)
        (claimed == some true)
        ((rs.filter (·.status != .verified)).all (·.status == .unverified)) with
      reason := if claimed == some false then said else [] }
  else match claimed with
    | some false => mk false (if said.isEmpty then .rejected else .stated said)
    | none => mk false .noVerdictLine
    | some true => mk true (.stated [])

/-! ### Proved claims -/

/-- DR-005: a claimed pass with anything unverified is not accepted. -/
theorem no_pass_with_unmet (line : Option (Bool × List Word)) (rs : List Req)
    (av : List Stage) (h : unverifiedIds rs ≠ []) :
    (deriveVerdict line rs av).passed = false := by
  simp only [deriveVerdict]
  cases hu : unverifiedIds rs with
  | nil => exact absurd hu h
  | cons _ _ => simp

/-- DR-017: no readable verdict line is a fail, even with every requirement verified. -/
@[dr_claim "DR-017.c10"]
theorem no_line_fails (rs : List Req) (av : List Stage) :
    (deriveVerdict none rs av).passed = false := by
  simp only [deriveVerdict, readVerdictLine]
  split <;> simp

/-- A pass requires every requirement verified and an explicit `PASS`. -/
@[dr_claim "DR-017.c11"]
theorem pass_iff (line : Option (Bool × List Word)) (rs : List Req) (av : List Stage) :
    (deriveVerdict line rs av).passed = true ↔
      unverifiedIds rs = [] ∧ (readVerdictLine line).1 = some true := by
  simp only [deriveVerdict]
  cases hu : unverifiedIds rs with
  | cons _ _ => simp
  | nil =>
    simp only [List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    rcases (readVerdictLine line) with ⟨c, s, w⟩
    rcases c with _ | _ | _ <;> simp

/-- DR-005.c3 / DR-017.c8: with anything unmet, the run loops back, a claimed pass is recorded
as overridden, and the feedback names exactly the unmet IDs, whatever the verdict line says
(#1). -/
@[dr_claim "DR-005.c3" "DR-017.c8"]
theorem unmet_feedback_names_ids (line : Option (Bool × List Word)) (rs : List Req)
    (av : List Stage) (h : unverifiedIds rs ≠ []) :
    (deriveVerdict line rs av).passed = false ∧
    (deriveVerdict line rs av).overridden = ((readVerdictLine line).1 == some true) ∧
    ∃ said, (deriveVerdict line rs av).feedback = .unmetIds (unverifiedIds rs) said := by
  simp only [deriveVerdict]
  cases hu : unverifiedIds rs with
  | nil => exact absurd hu h
  | cons _ _ => simp

/-- DR-017.c13: the stage comes from the `<stage>` slot of `VERDICT: FAIL <stage> — <reason>`
and nowhere else (#2): a stage word in the reason, or anywhere on a `PASS` line, never
becomes the target. -/
@[dr_claim "DR-017.c13"]
theorem target_from_slot_only (passed : Bool) (ws : List Word) :
    (readVerdictLine (some (passed, ws))).2.1 =
      if passed then none else ws.head?.bind targetWord := by
  cases passed with
  | true => rfl
  | false =>
    cases ws with
    | nil => rfl
    | cons w ws => cases h : targetWord w <;> simp [readVerdictLine, h]

/-- The plan's R2 failed, but the validator wrote `VERDICT: PASS — all good`. -/
def ledgerR2Failed : List Req :=
  [⟨"R1", "divide() raises ValueError on zero", .verified⟩,
   ⟨"R2", "a test covers the zero case", .failed⟩]

/-- The two issue scenarios, after the fix. -/
theorem issue_examples :
    (deriveVerdict (some (true, ["all", "good"])) ledgerR2Failed).feedback =
      .unmetIds ["R2"] ["all", "good"] ∧
    (deriveVerdict (some (false, ["the", "test", "for", "the", "plan", "parser", "fails"]))
      ledgerR2Failed).target = .execute := by decide +kernel

/-! ### Refuted claims (witnesses on the model of the code as written) -/

/-- Before #3: DR-017 said a requested stage the workflow lacks "is routed to the earliest stage
that exists". In craft (`plan, execute`), `design` is routed to Execute, not Plan. Kept as the
record of the finding. -/
theorem craft_design_goes_to_execute_before :
    resolveTarget (some .design) [.plan, .execute] = .execute := by decide +kernel

/-- DR-017 (amended, #3): a loopback target the tier does not have is routed to Execute, or to
the tier's first stage when it has no Execute; it never fails the runner. -/
@[dr_claim "DR-017.c12"]
theorem missing_stage_goes_to_execute (s : Stage) (av : List Stage) (h : s ∉ av) :
    resolveTarget (some s) av = if Stage.execute ∈ av then .execute else av.headD .execute := by
  simp [resolveTarget, h]

/-- Before #6: DR-005 says downstream stages update "only the status value". `require_same_ids`
compares IDs only, and the stage's ledger was adopted whole, so Execute could weaken what R1
promises and the weaker text became canonical. The ID check still accepts this ledger (a changed
text is not a refusal); since #6 the plan's text is what is kept
(`AutoSE.Pipeline.Ledger.downstream_updates_status_only`). Kept as the record of the finding. -/
theorem description_rewrite_accepted_before :
    sameIds [⟨"R1", "divide() raises ValueError on zero", .notStarted⟩]
            [⟨"R1", "documented that divide() may fail", .implemented⟩] = true := by decide +kernel

end AutoSE
