/-
The requirements ledger and the derived verdict: `src/logic/requirements.py`
(`require_same_ids`, `unverified_ids`) and `src/logic/workflows/verdict.py`
(`derive_verdict`, `_read_verdict_line`, `_resolve_target`).

Text is abstracted to the level the code's regexes actually decide on:
* a ledger item is `(id, description, status)`;
* the rest of a `VERDICT:` line is a list of words. `_TARGET` is `\b(design|plan|execute)\b`, so
  the first word that *is* one of those names (case-insensitively) is the target, and the
  feedback is everything after it. A word such as `execution` is not a target word.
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
`none` means there was no verdict line. -/
@[py_mirror "logic.workflows.verdict._read_verdict_line"]
def readVerdictLine : Option (Bool × List Word) → Option Bool × Option Stage × List Word
  | none => (none, none, [])
  | some (passed, rest) =>
    match rest.findIdx? (fun w => (targetWord w).isSome) with
    | none => (some passed, none, rest)
    | some i => (some passed, targetWord rest[i]!, rest.drop (i + 1))

/-- `_resolve_target`: the stated stage if the workflow has it, else `execute` if present,
else the first available stage. -/
@[py_mirror "logic.workflows.verdict._resolve_target"]
def resolveTarget (stated : Option Stage) (available : List Stage) : Stage :=
  match stated with
  | some s => if s ∈ available then s
              else if Stage.execute ∈ available then .execute else available.headD .execute
  | none => if Stage.execute ∈ available then .execute else available.headD .execute

/-- The parts of `Verdict` the runner acts on. Feedback is either the validator's own words
or the runner's generated message naming the unmet IDs. -/
inductive Feedback where
  | stated (words : List Word)
  | unmetIds (ids : List String)
  | rejected
  | noVerdictLine
  deriving DecidableEq, Repr

structure Verdict where
  passed : Bool
  target : Stage
  feedback : Feedback
  unmet : List String
  overridden : Bool
  uncheckedOnly : Bool
  deriving DecidableEq, Repr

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
    -- `feedback = stated_feedback or "These requirements are not verified: ..."`
    mk false (if said.isEmpty then .unmetIds unmet else .stated said)
      (claimed == some true)
      ((rs.filter (·.status != .verified)).all (·.status == .unverified))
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

/-! ### Refuted claims (witnesses on the model of the code as written) -/

/-- The plan's R2 failed, but the validator wrote `VERDICT: PASS — all good`. -/
def ledgerR2Failed : List Req :=
  [⟨"R1", "divide() raises ValueError on zero", .verified⟩,
   ⟨"R2", "a test covers the zero case", .failed⟩]

/-- DR-005: a refused pass loops back "with the specific unmet requirement IDs surfaced as
feedback". The validator's own words replace the IDs: the loopback says "all good" and never
names R2. -/
@[dr_refutes "DR-005.c3" "DR-017.c8" 1]
theorem claimed_pass_text_hides_unmet :
    let v := deriveVerdict (some (true, ["all", "good"])) ledgerR2Failed
    v.passed = false ∧ v.overridden = true ∧ v.feedback = .stated ["all", "good"] ∧
    v.unmet = ["R2"] := by decide +kernel

/-- DR-017: the loopback goes to the stage the validator names. Any target word anywhere in
the line is taken as the target, so prose that mentions "the plan" in passing sends the run
back to Plan. -/
@[dr_refutes "DR-017.c13" 2]
theorem prose_word_picks_target :
    (deriveVerdict (some (false, ["the", "test", "for", "the", "plan", "parser", "fails"]))
      ledgerR2Failed).target = .plan := by decide +kernel

/-- DR-017: a requested stage the workflow lacks "is routed to the earliest stage that exists".
In craft (`plan, execute`), `design` is routed to Execute, not Plan. -/
@[dr_refutes "DR-017.c12" 3]
theorem craft_design_goes_to_execute :
    resolveTarget (some .design) [.plan, .execute] = .execute := by decide +kernel

/-- DR-005: downstream stages update "only the status value". `require_same_ids` compares IDs
only, so Execute can weaken what R1 promises and the weaker text becomes canonical. -/
@[dr_refutes "DR-005.c5" 6]
theorem description_rewrite_accepted :
    sameIds [⟨"R1", "divide() raises ValueError on zero", .notStarted⟩]
            [⟨"R1", "documented that divide() may fail", .implemented⟩] = true := by decide +kernel

end AutoSE
