/-
Structural facts about the pipeline, as fact tables mirrored from the source, and the claims
that rest on them. `tests/model/test_differential_pipeline.py::test_facts_match_source`
recomputes every table from `src/` (by `ast` or by importing the module) and compares it with
`pipelineFactsJson` from `autose-model`, so a change to the code that breaks a table fails a
test before it can make a theorem here say something false.

Also here: the small pure mirrors those claims need (`limits.py`, `resolve_prompt`,
`TurnRecord.from_dict`'s ledger, the dashboard's plan wait).
-/
import AutoSEModel.Trace
import AutoSEModel.Tier
import AutoSEModel.Verdict
import AutoSEModel.Staged
import AutoSEModel.Pipeline.Ledger
import AutoSEModel.Providers.Config

namespace AutoSE.Pipeline.Facts

open AutoSE

/-! ## The tables -/

/-- Files under `src/` other than `logic/tiers.py` that spell a tier name (`spark`, `craft`,
`forge`) as a whole string constant, an attribute, a name, or a keyword argument. None since
#35: `Tuning`'s sections, the classifier's prose hints and guidance, and spark's round cap,
prompt and refusal take the names from `tiers.py`. Prose that mentions a tier inside a longer
string (docstrings, stage prompts, the window notes) is not counted. -/
def tierNameSites : List String := []

/-- `tierNameSites` before #35. -/
def tierNameSitesBefore : List String :=
  ["logic/classifier.py", "logic/tuning.py", "logic/workflows/spark.py"]

/-- `TIER_SPECS[t].stages`. -/
def tierSpecStages : List (String × List String) :=
  [("spark", []), ("craft", ["plan", "execute"]), ("forge", ["design", "plan", "execute"])]

/-- `TIER_RANK`'s names. -/
def tierNamesStr : List String := ["spark", "craft", "forge"]

/-- `is_tier(value)`. -/
@[py_mirror "logic.tiers.is_tier"]
def isTierStr (s : String) : Bool := tierNamesStr.contains s

/-- `str.strip().lower()` on ASCII text. -/
def stripLower (s : String) : String :=
  let isSp (c : Char) := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'
  String.ofList ((((s.toList.dropWhile isSp).reverse.dropWhile isSp).reverse).map Char.toLower)

/-- `normalise_tier(value, fallback=craft)` on text. -/
@[py_mirror "logic.tiers.normalise_tier"]
def normaliseTierStr (s : String) (fallback : String := "craft") : String :=
  let c := stripLower s
  if tierNamesStr.contains c then c else fallback

/-- `TierSpec.rank`: the tier's place in `TIER_RANK`.
py_state logic.tiers.TierSpec: stages=-(the table tierSpecStages, every tier's stages, checked by test_tier_specs and the pipeline facts), summary=-(the table tierSummaries, checked through describe_tier), classifier_hint=-(prompt text for the classifier, DR-003; no decision mirrored here reads it), classifier_examples=-(prompt text for the classifier; no decision mirrored here reads it), text_hints=-(prompt text for the classifier; no decision mirrored here reads it) -/
@[py_mirror "logic.tiers.TierSpec.rank"]
def tierSpecRank (name : String) : Nat := tierNamesStr.idxOf name

/-- `TierSpec.is_multi_stage`: more than one stage. -/
@[py_mirror "logic.tiers.TierSpec.is_multi_stage"]
def tierSpecMultiStage (name : String) : Bool :=
  ((tierSpecStages.lookup name).getD []).length > 1

/-- `TIER_SPECS[t].summary`. -/
def tierSummaries : List (String × String) :=
  [("spark", "A single direct pass — answer a question, or make one small edit."),
   ("craft", "Plan then Execute — the everyday pipeline."),
   ("forge", "Design then Plan then Execute.")]

/-- `describe_tier(tier)`: the summary of the tier the text normalises to. -/
@[py_mirror "logic.tiers.describe_tier"]
def describeTier (s : String) : String := ((tierSummaries.lookup (normaliseTierStr s))).getD ""

/-- `CRAFT_STAGES`, `FORGE_STAGES`: what the workflows actually run. -/
def craftStages : List String := ["plan", "execute"]
def forgeStages : List String := ["design", "plan", "execute"]

/-- `CraftWorkflow.__init__`: the staged runner for the `craft` tier over `CRAFT_STAGES`, as its
`tier` and `stages` read back. `bounds` and the other keyword arguments pass through to
`StagedWorkflow.__init__` unchanged; their state (`_explicit_bounds`, `_clock_source`,
`_pause`) is modelled with `StagedWorkflow`, in its own batch. -/
@[py_mirror "logic.workflows.craft.CraftWorkflow.__init__"]
def craftWorkflow : String × List String := ("craft", craftStages)

/-- `ForgeWorkflow.__init__`: the staged runner for the `forge` tier over `FORGE_STAGES`, as its
`tier` and `stages` read back; `bounds` and the other keyword arguments pass through, as for
`craftWorkflow`. -/
@[py_mirror "logic.workflows.forge.ForgeWorkflow.__init__"]
def forgeWorkflow : String × List String := ("forge", forgeStages)

/-- `STAGES[s].allowed_statuses`, sorted. -/
def stageStatuses : List (String × List String) :=
  [("design", []), ("plan", ["Not Started"]),
   ("execute", ["Blocked", "Implemented", "In Progress"]),
   ("validate", ["Failed", "Unverified", "Verified"])]

/-- The `spark` workflow: is it a `StagedWorkflow`, does `spark.py` import the ledger module,
does its registry offer `write_file` / `edit_file`, its default `max_tool_rounds`, and whether
its `edit_file` is `OneFileEdits` with `SPARK_MAX_FILES` (#36). -/
structure SparkFacts where
  staged : Bool
  importsRequirements : Bool
  hasWriteFile : Bool
  hasEditFile : Bool
  defaultMaxToolRounds : Int
  editFilesCap : Option Nat
  deriving DecidableEq, Repr

def spark : SparkFacts := ⟨false, false, false, true, -1, some 1⟩

/-- `SPARK_MAX_FILES`. -/
def sparkMaxFiles : Nat := 1

/-- `OneFileEdits.__call__`, for a turn that has changed `changed` (as `_file_key` names them):
an edit to `file` that would succeed (`ok`) or fail. Whether it runs, and the files changed
after it. Whether it runs is `OneFileEdits.precheck`'s answer, which the executor asks before the
approval gate (#200, `AutoSE.Pipeline.SparkGate`). -/
@[py_mirror "logic.workflows.spark.OneFileEdits.__call__"
  "logic.workflows.spark.OneFileEdits.precheck"]
def sparkEdit (cap : Nat) (changed : List String) (file : String) (ok : Bool) :
    Bool × List String :=
  if cap ≤ changed.length ∧ file ∉ changed then (false, changed)
  else (true, if ok ∧ file ∉ changed then changed ++ [file] else changed)

/-- A spark turn's edits, in order: the files it has changed at the end. -/
def sparkTurn (cap : Nat) (edits : List (String × Bool)) (changed : List String := []) :
    List String :=
  edits.foldl (fun acc e => (sparkEdit cap acc e.1 e.2).2) changed

theorem sparkEdit_le (cap : Nat) (changed : List String) (file : String) (ok : Bool)
    (h : changed.length ≤ cap) : (sparkEdit cap changed file ok).2.length ≤ cap := by
  unfold sparkEdit
  split
  · exact h
  · rename_i hc
    split
    · rename_i ho
      simp only [List.length_append, List.length_singleton]
      have : ¬ cap ≤ changed.length := fun hcap => hc ⟨hcap, ho.2⟩
      omega
    · exact h

theorem sparkTurn_le (cap : Nat) (edits : List (String × Bool)) (changed : List String)
    (h : changed.length ≤ cap) : (sparkTurn cap edits changed).length ≤ cap := by
  induction edits generalizing changed with
  | nil => simpa [sparkTurn] using h
  | cons e rest ih =>
    simp only [sparkTurn, List.foldl_cons]
    exact ih _ (sparkEdit_le cap changed e.1 e.2 h)

/-- Every `return WorkflowOutcome(...)` in `StagedWorkflow.stream`: its `stop_reason`, and
whether it passes `requirements=as_payload(memory.requirements)`,
`artifacts=memory.artifacts` and `files_changed=memory.files_changed`. -/
def outcomeReturns : List (String × Bool × Bool × Bool) :=
  [("completed", true, true, true), ("cancelled", true, true, true),
   ("_bound_reason", true, true, true), ("stage_failed", true, true, true)]

/-- Functions that build a dict with an `"evidence"` key from a `.evidence` attribute. -/
def ledgerPayloadSites : List String := ["logic.requirements.as_payload"]

/-- Code-level booleans, each named for what the test checks. -/
structure Flags where
  stageFinishedUsesAsPayload : Bool
  turnHasRequirements : Bool
  recordWritesRequirements : Bool
  recordReadsRequirementsOptional : Bool
  payloadSendsRequirements : Bool
  sessionPlanReviewDefaultNone : Bool
  setPlanReviewTakesSessionId : Bool
  buildAgentInAttemptLoop : Bool
  stagePromptInAttemptLoop : Bool
  sessionContextFirstStageOnly : Bool
  validatePromptResolved : Bool
  trackCommandsWithChanges : Bool
  diffSectionValidateOnly : Bool
  diffNoteSaysComputed : Bool
  diffNoteSaysNotExecuteAccount : Bool
  diffNoteSaysShellNotShown : Bool
  commandsSectionValidateOnly : Bool
  commandsHeadingRight : Bool
  ledgerRuleAllowsInputEvidence : Bool
  requirementFrozen : Bool
  requirementsImportsInference : Bool
  deriving DecidableEq, Repr

def flags : Flags := {
  stageFinishedUsesAsPayload := true
  turnHasRequirements := true
  recordWritesRequirements := true
  recordReadsRequirementsOptional := true
  payloadSendsRequirements := true
  sessionPlanReviewDefaultNone := true
  setPlanReviewTakesSessionId := true
  buildAgentInAttemptLoop := true
  stagePromptInAttemptLoop := true
  sessionContextFirstStageOnly := true
  validatePromptResolved := true
  trackCommandsWithChanges := true
  diffSectionValidateOnly := true
  diffNoteSaysComputed := true
  diffNoteSaysNotExecuteAccount := true
  diffNoteSaysShellNotShown := true
  commandsSectionValidateOnly := true
  commandsHeadingRight := true
  ledgerRuleAllowsInputEvidence := true
  requirementFrozen := true
  requirementsImportsInference := false
}

/-- Callers of `Session.request_tier`, and whether the same function classifies first. -/
def requestTierCallers : List (String × Bool) := [("logic.session.Session.stream", true)]

/-- Callers of `Session.review_plans_with`. -/
def reviewGateSetters : List String := ["gui.bridge.SessionBridge.set_plan_review"]

/-- Modules whose functions call `request_stop`, per adapter package. -/
def stopCallers : List String := ["gui.bridge", "tui.app", "tui.headless"]
def adapters : List String := ["gui", "tui"]

/-- Module-level names in `workflows/prompts.py` that are a Validate system prompt. -/
def validatePromptConstants : List String := ["VALIDATE_PROMPT"]

/-- Defaults of `WorkflowBounds` and of each tier's `TierBounds`. -/
def workflowBoundsDefaults : List (String × Int) :=
  [("max_validation_iterations", -1), ("time_budget_seconds", -1), ("max_format_retries", -1),
   ("max_tool_rounds", -1)]
def tierBoundsDefaults : List (String × List (String × Int)) :=
  [("spark", workflowBoundsDefaults), ("craft", workflowBoundsDefaults),
   ("forge", workflowBoundsDefaults)]

/-! ## `limits.py` -/

@[py_mirror "logic.limits.is_unlimited"]
def isUnlimited (v : Option Int) : Bool :=
  match v with | none => true | some x => decide (x < 0)

@[py_mirror "logic.limits.count_limit"]
def countLimit (v : Option Int) (minimum : Int := 1) : Option Int :=
  if isUnlimited v then none else v.map (max minimum)

@[py_mirror "logic.limits.duration_limit"]
def durationLimit (v : Option Int) : Option Int :=
  if isUnlimited v || v == some 0 then none else v

/-- `WorkflowBounds.unlimited`, from raw configured values. -/
@[py_mirror "logic.workflows.staged.WorkflowBounds.unlimited"]
def boundsUnlimited (iters budget retries rounds : Int) : Bool :=
  (countLimit (some iters)).isNone && (durationLimit (some budget)).isNone &&
  (countLimit (some retries) 0).isNone && (countLimit (some rounds)).isNone

def lookupD (l : List (String × Int)) (k : String) : Int := ((l.find? (·.1 == k)).map (·.2)).getD 0

/-- DR-009 (amended by DR-030): every bound defaults to unlimited, for `WorkflowBounds()` and
for every tier's tuning (`_bounds_from_tuning`); what stops a run by default is the user's stop,
which ends it at the next stage boundary (`AutoSE.Staged.cancel_at_boundary`). -/
@[dr_claim "DR-009.c1"]
theorem defaults_unlimited :
    boundsUnlimited (lookupD workflowBoundsDefaults "max_validation_iterations")
      (lookupD workflowBoundsDefaults "time_budget_seconds")
      (lookupD workflowBoundsDefaults "max_format_retries")
      (lookupD workflowBoundsDefaults "max_tool_rounds") = true ∧
    tierBoundsDefaults.all (fun (_, d) =>
      boundsUnlimited (lookupD d "max_validation_iterations") (lookupD d "time_budget_seconds")
        (lookupD d "max_format_retries") (lookupD d "max_tool_rounds")) = true ∧
    (∀ st b o os (s : Staged.St), s.index < st.length → Staged.overBudget b s.elapsed = false →
      s.cancel = true → (Staged.run st b (o :: os) s).1 = .cancelled) := by
  exact ⟨by decide, by decide, fun st b o os s hi hb hc => Staged.cancel_at_boundary st b o os s hi hb hc⟩

/-! ## DR-003 -/

/-- DR-003, before #35: one tier list "that all routing, CLI options, and session-state code
derive from rather than re-hardcoding". The config sections (`Tuning.spark/craft/forge`, read by
name in `Tuning.from_mapping`), the classifier's prose hints and the spark workflow's tuning
lookup spelled the tier names themselves; a tier added to `TIERS` would not reach them. -/
theorem tier_names_rehardcoded_before :
    tierNameSitesBefore ≠ [] ∧ "logic/tuning.py" ∈ tierNameSitesBefore := by
  decide

/-- DR-003 (#35): no file under `src/` but `tiers.py` spells a tier name as code (`tierNameSites`
says what is counted), and `Tuning`'s
per-tier sections are built from the tier list, so every tier in it, the shipped three or one
added later, has bounds: the ones its `tuning.<tier>` section configures, or the defaults. -/
@[dr_claim "DR-003.c1"]
theorem tiers_single_source :
    tierNameSites = [] ∧
    (∀ (tiers : List String) (given : String → Option Providers.Config.Bounds) (t : String),
      t ∈ tiers → Providers.Config.boundsFromTuning t (Providers.Config.tierTuning tiers given) =
        some ((given t).getD Providers.Config.defaultBounds)) ∧
    Providers.Config.tierNames = tierSpecStages.map (·.1) :=
  ⟨rfl, Providers.Config.every_tier_has_bounds, rfl⟩

/-- DR-003 (the structural half of the `spark` sentence, added as c8): no planning stage, no
ledger, no multi-stage flow. -/
@[dr_claim "DR-003.c8"]
theorem spark_has_no_pipeline :
    tierSpecStages.lookup "spark" = some [] ∧ spark.staged = false ∧
    spark.importsRequirements = false := by decide

/-- DR-003.c4, with c9 (#36, decision #142): no planning stage, no ledger, no multi-stage flow,
no `write_file`, and one file per turn: whatever edits a turn sends, in whatever order and
whether they succeed or not, its `edit_file` leaves at most one file changed. Writes through an
approved `run_command` are outside this (DR-003, amended). -/
@[dr_claim "DR-003.c4" "DR-003.c9"]
theorem spark_changes_at_most_one_file :
    tierSpecStages.lookup "spark" = some [] ∧ spark.staged = false ∧
    spark.importsRequirements = false ∧ spark.hasWriteFile = false ∧
    spark.editFilesCap = some 1 ∧
    ∀ edits, (sparkTurn 1 edits).length ≤ 1 :=
  ⟨by decide, rfl, rfl, rfl, rfl, fun edits => sparkTurn_le 1 edits [] (by simp)⟩

/-- The issue's turn now: three edits to three files change only the first. -/
example : sparkTurn 1 [("a.py", true), ("b.py", true), ("c.py", true)] = ["a.py"] := by decide

/-- The #36 witness, still true of the facts: `edit_file` is in the registry and the round cap
defaults to unlimited. Before #36 nothing else bounded the files one turn changed. Untagged:
DR-003.c4 is now proved above. -/
theorem spark_edits_unbounded :
    spark.hasEditFile = true ∧ countLimit (some spark.defaultMaxToolRounds) = none := by decide

/-- DR-003 described craft as Plan → Execute → Validate (DR-003.c5, superseded by DR-083).
What still holds: craft's stages come from the one tier table, Plan writes the IDed ledger,
Execute updates it with its own statuses, and the verdict code stays fail-closed for any tier
that still runs Validate. -/
theorem craft_shape :
    tierSpecStages.lookup "craft" = some craftStages ∧
    stageStatuses.lookup "plan" = some ["Not Started"] ∧
    stageStatuses.lookup "execute" = some ["Blocked", "Implemented", "In Progress"] ∧
    (∀ line rs av, unverifiedIds rs ≠ [] → (deriveVerdict line rs av).passed = false) ∧
    (∀ rs av, (deriveVerdict none rs av).passed = false) :=
  ⟨rfl, rfl, rfl, fun line rs av h => no_pass_with_unmet line rs av h,
   fun rs av => no_line_fails rs av⟩

/-- DR-003: forge is craft with Design in front. -/
@[dr_claim "DR-003.c6"]
theorem forge_shape :
    forgeStages = "design" :: craftStages ∧ tierSpecStages.lookup "forge" = some forgeStages ∧
    stageStatuses.lookup "design" = some [] := by decide

/-! ## DR-083 -/

/-- DR-083: craft is Plan → Execute and forge is Design → Plan → Execute, in what the workflows
run and in the tier table. -/
@[dr_claim "DR-083.c1"]
theorem no_validate_stage :
    craftStages = ["plan", "execute"] ∧ forgeStages = ["design", "plan", "execute"] ∧
    tierSpecStages.lookup "craft" = some craftStages ∧
    tierSpecStages.lookup "forge" = some forgeStages := by decide

/-- DR-083: the ledger ends as Execute left it; no stage that craft or forge runs may set
`Verified`. -/
@[dr_claim "DR-083.c2"]
theorem nothing_marked_verified :
    ∀ st ∈ craftStages ++ forgeStages, ∀ allowed, stageStatuses.lookup st = some allowed →
      "Verified" ∉ allowed := by decide

/-! ## DR-005 -/

/-- DR-005: the ledger is parsed by deterministic code with no model call (`requirements.py`
imports nothing from inference; the parser is the pure function `Ledger.parse`) into frozen
records. -/
@[dr_claim "DR-005.c2"]
theorem parse_is_deterministic (allowed : List Ledger.Str) (text : Ledger.Str) :
    flags.requirementFrozen = true ∧ flags.requirementsImportsInference = false ∧
    Ledger.parse allowed text = Ledger.parse allowed text := ⟨rfl, rfl, rfl⟩

/-! ## DR-017 -/

/-- DR-017: an explicit `FAIL` is honoured even with every requirement verified. -/
@[dr_claim "DR-017.c9"]
theorem explicit_fail_honoured (words : List Word) (rs : List Req) (av : List Stage)
    (h : unverifiedIds rs = []) : (deriveVerdict (some (false, words)) rs av).passed = false := by
  cases hp : (deriveVerdict (some (false, words)) rs av).passed
  · rfl
  · exfalso
    have h2 := ((pass_iff (some (false, words)) rs av).mp hp).2
    cases words with
    | nil => simp [readVerdictLine] at h2
    | cons w ws => cases hw : targetWord w <;> simp [readVerdictLine, hw] at h2

/-! ## DR-009 -/

/-- DR-009: cancellation is implemented, cooperative and keeps the partial result: every adapter
package has a caller of `request_stop`, a stop at a stage boundary ends the run `cancelled`, and
the cancelled outcome carries the artifacts, the changed files and the ledger. -/
@[dr_claim "DR-009.c6"]
theorem cancellation_offered_and_kept :
    adapters.all (fun a => stopCallers.any (fun m => a.isPrefixOf m)) = true ∧
    (outcomeReturns.find? (·.1 == "cancelled")).map (·.2) = some (true, true, true) ∧
    (∀ st b o os (s : Staged.St), s.index < st.length → Staged.overBudget b s.elapsed = false →
      s.cancel = true → (Staged.run st b (o :: os) s).1 = .cancelled) :=
  ⟨by decide +kernel, by decide +kernel, fun st b o os s hi hb hc => Staged.cancel_at_boundary st b o os s hi hb hc⟩

/-! ## DR-038 -/

/-- DR-038: every outcome `stream` returns (completed, stopped, bound-exhausted, failed) carries
the ledger as `as_payload` data. -/
@[dr_claim "DR-038.c1"]
theorem every_outcome_carries_ledger :
    outcomeReturns.all (fun r => r.2.1) = true ∧
    ["completed", "cancelled", "_bound_reason"].all (fun k => outcomeReturns.any (·.1 == k)) = true := by
  decide

/-- DR-038: `as_payload` is the one place the ledger becomes plain data, and `stage_finished`
uses it. -/
@[dr_claim "DR-038.c2"]
theorem one_payload_site :
    ledgerPayloadSites = ["logic.requirements.as_payload"] ∧ flags.stageFinishedUsesAsPayload = true := by
  decide

/-- DR-038: the turn keeps the ledger, the session file stores it, and the turn payload sends it. -/
@[dr_claim "DR-038.c3"]
theorem ledger_travels :
    flags.turnHasRequirements = true ∧ flags.recordWritesRequirements = true ∧
    flags.payloadSendsRequirements = true := by decide

/-- `TurnRecord.from_dict`'s ledger: `document.get("requirements", ())`, mappings only, every key
read with `""` as its default. A stored item is `none` when it is not a mapping. -/
@[py_mirror "logic.persistence.TurnRecord.from_dict"]
def fromDictReqs (stored : Option (List (Option (List (String × String))))) : List (List String) :=
  (stored.getD []).filterMap fun item =>
    item.map fun kv => ["id", "status", "description", "evidence"].map fun k =>
      ((kv.find? (·.1 == k)).map (·.2)).getD ""

/-- DR-038: the field is optional on read: a record without it reads as no ledger. -/
@[dr_claim "DR-038.c4"]
theorem ledger_optional_on_read : fromDictReqs none = [] ∧ flags.recordReadsRequirementsOptional = true :=
  ⟨rfl, rfl⟩

/-! ## DR-045 -/

/-- One second of `pending.answered.wait(1.0)` in `_review_plan`'s loop. -/
structure Tick where
  answered : Bool := false
  stopRequested : Bool := false
  deriving Repr

inductive Waited where
  | answered | stopped | waiting
  deriving DecidableEq, Repr

def quiet : Tick := {}

/-- `while not pending.answered.wait(1.0): if live.session.stop_requested: ... break`. -/
@[py_mirror "gui.bridge.SessionBridge._review_plan" "gui.bridge._BridgePlanGate.review"]
def waitPlan : List Tick → Waited
  | [] => .waiting
  | t :: ts => if t.answered then .answered else if t.stopRequested then .stopped else waitPlan ts

/-- DR-045: a plan waits without a timeout (any number of quiet seconds is still waiting), and a
stop ends the wait. -/
@[dr_claim "DR-045.c7"]
theorem plan_waits_until_answer_or_stop (n : Nat) (ts : List Tick) :
    waitPlan (List.replicate n quiet) = .waiting ∧
    waitPlan (List.replicate n quiet ++ ({ stopRequested := true } :: ts)) = .stopped := by
  induction n with
  | zero => simp [waitPlan]
  | succ n ih => simpa [List.replicate_succ, waitPlan, quiet] using ih

/-- DR-045: review is off by default (`Session` starts with no gate) and per session: the one
place that attaches a gate is the dashboard's per-session switch. -/
@[dr_claim "DR-045.c8"]
theorem review_off_by_default :
    flags.sessionPlanReviewDefaultNone = true ∧
    reviewGateSetters = ["gui.bridge.SessionBridge.set_plan_review"] ∧
    flags.setPlanReviewTakesSessionId = true := by decide

/-! ## DR-049 -/

/-- DR-049: `request_tier` keeps the ratchet and its only caller uses it for a classification. -/
@[dr_claim "DR-049.c1"]
theorem request_tier_for_classification :
    requestTierCallers.all (·.2) = true ∧
    ∀ c p, stepTier c (.classified p) = ratchet (some c) p := ⟨by decide, fun _ _ => rfl⟩

/-- DR-049: classification after a manual choice ratchets from the chosen tier. -/
@[dr_claim "DR-049.c3"]
theorem classify_after_choice (c t : Tier) (p : RawTier) :
    stepTier (stepTier c (.chosen (.known t))) (.classified p) = ratchet (some t) p ∧
    t ≤ stepTier (stepTier c (.chosen (.known t))) (.classified p) :=
  ⟨rfl, ratchet_ge_current t p⟩

/-! ## DR-069 -/

/-- DR-069: clean memory per stage is unchanged: a fresh agent is built for every attempt, the
named files go into the prompt, and session history reaches only the first stage, which is never
Execute. -/
@[dr_claim "DR-069.c4"]
theorem execute_memory_clean :
    flags.buildAgentInAttemptLoop = true ∧ flags.sessionContextFirstStageOnly = true ∧
    craftStages.head? ≠ some "execute" ∧ forgeStages.head? ≠ some "execute" := by decide

/-! ## DR-071 -/

/-- DR-071: the diff goes to Validate only, under its heading, with a note that AutoSE computed
it and that it is not the implementation stage's account. -/
@[dr_claim "DR-071.c1"]
theorem diff_section_labelled :
    flags.diffSectionValidateOnly = true ∧ flags.diffNoteSaysComputed = true ∧
    flags.diffNoteSaysNotExecuteAccount = true := by decide

/-! ## DR-072 -/

/-- `resolve_prompt`: a non-blank override replaces the default. -/
@[py_mirror "logic.prompt_overrides.resolve_prompt"]
def resolvePrompt (default : String) (override : Option String) : String :=
  match override with
  | some o => if o.trimAscii.isEmpty then default else o
  | none => default

/-- `_known`: the placeholders a prompt may use, braced and sorted, or `(none)`. -/
@[py_mirror "logic.prompt_overrides._known"]
def knownPlaceholders (names : List String) : String :=
  if names.isEmpty then "(none)"
  else ", ".intercalate ((names.mergeSort (fun a b => decide (a ≤ b))).map fun n => "{" ++ n ++ "}")

/-- What `str.format` did with a template, the oracle `format_prompt` reads: the text, a
`KeyError` naming a field, or one of the other errors it catches, with its message. -/
inductive Formatted where
  | ok (text : String)
  | keyError (field : String)
  | otherError (message : String)
  deriving DecidableEq, Repr

/-- `format_prompt(template, **values)`: the text, or the `ConfigurationError` message. *names*
are the placeholders given. -/
@[py_mirror "logic.prompt_overrides.format_prompt"]
def formatPrompt (names : List String) : Formatted → Except String String
  | .ok text => .ok text
  | .keyError field => .error ("prompt has an unresolvable placeholder: {" ++ field ++
      "}. Known placeholders here: " ++ knownPlaceholders names ++
      ". Double a literal brace to escape it: {{ }}.")
  | .otherError message => .error ("prompt is not a valid template: " ++ message ++
      ". Known placeholders here: " ++ knownPlaceholders names ++
      ". Double a literal brace to escape it: {{ }}.")

/-- DR-072: there is one Validate prompt, used for every change; a configured `validate` prompt
replaces it. -/
@[dr_claim "DR-072.c1"]
theorem one_validate_prompt (d o : String) (ho : o.trimAscii.isEmpty = false) :
    validatePromptConstants = ["VALIDATE_PROMPT"] ∧ flags.validatePromptResolved = true ∧
    resolvePrompt d (some o) = o ∧ resolvePrompt d none = d := by
  refine ⟨rfl, rfl, by simp [resolvePrompt, ho], rfl⟩

/-- DR-072: Validate gets the kept commands under "Commands run after the last edit". -/
@[dr_claim "DR-072.c5"]
theorem commands_to_validate :
    flags.commandsSectionValidateOnly = true ∧ flags.commandsHeadingRight = true ∧
    flags.trackCommandsWithChanges = true := by decide

/-- DR-072: the ledger rule allows `Verified` from what AutoSE put in the input, and the runner
accepts such a `Verified` as it accepts any other. -/
@[dr_claim "DR-072.c6"]
theorem verified_from_input :
    flags.ledgerRuleAllowsInputEvidence = true ∧
    (deriveVerdict (some (true, [])) [⟨"R1", "tests pass", .verified⟩]).passed = true := by
  decide +kernel

end AutoSE.Pipeline.Facts
