/-
What a stage is told, and how the classifier asks and reads:

* `StageAgent._split_prompt`, `BaseAgent._with_stage_rules`, the first messages of a call
  (`_iterate`'s `seed` + `add_user`) and of `repair_output` (DR-067);
* `TaskClassifier`'s `reasoning_effort` and `_read` (DR-020);
* the Ollama client's tool-call parse errors (DR-039), on the existing `Retry.classifyOllama`.

Prompts are `List Char` after `format_prompt` has filled `{workspace}`.
-/
import AutoSEModel.Trace
import AutoSEModel.Retry
import AutoSEModel.AgentLoop.Memory

namespace AutoSE.AgentLoop

/-! ### DR-067: one shared system message -/

/-- `StageAgent._split_prompt`: (system message, stage rules). -/
@[py_mirror "logic.workflows.stages.StageAgent._split_prompt"
  "logic.workflows.stages.StageAgent.system_prompt" "logic.workflows.stages.StageAgent.stage_rules"]
def splitPrompt (full shared : List Char) : List Char × List Char :=
  if shared.isPrefixOf full then (shared, trimList (full.drop shared.length)) else (full, [])

/-- `BaseAgent._with_stage_rules`. -/
@[py_mirror "logic.common.agent.BaseAgent._with_stage_rules"]
def withStageRules (rules prompt : List Char) : List Char :=
  if rules = [] then prompt else rules ++ "\n\n".toList ++ prompt

inductive Role where
  | system | context | user | assistant
  deriving Repr, DecidableEq

/-- The messages a stage call starts with: `memory.seed(system_prompt(), session_context)`, then
`add_user(_with_stage_rules(prompt))`. -/
def firstMessages (full shared : List Char) (ctx : List (List Char)) (prompt : List Char) :
    List (Role × List Char) :=
  let p := splitPrompt full shared
  [(.system, p.1)] ++ ctx.map (fun m => (.context, m)) ++ [(.user, withStageRules p.2 prompt)]

/-- `BaseAgent.repair_output`'s messages (the complaint turn abstracted to its text). -/
@[py_mirror "logic.common.agent.BaseAgent.repair_output"]
def repairMessages (full shared prompt previous complaint : List Char) : List (Role × List Char) :=
  let p := splitPrompt full shared
  [(.system, p.1), (.user, withStageRules p.2 prompt), (.assistant, previous), (.user, complaint)]

/-- Fact table: for each built-in stage, whether its prompt (`STAGES[name].system_prompt`) begins
with `SHARED_PROMPT` (recomputed from `src/` by the differential tests). -/
def builtinShared : List (String × Bool) :=
  [("design", true), ("plan", true), ("execute", true), ("validate", true)]

theorem split_shared (shared rest : List Char) :
    splitPrompt (shared ++ rest) shared = (shared, trimList rest) := by
  have : shared.isPrefixOf (shared ++ rest) = true :=
    List.isPrefixOf_iff_prefix.mpr (List.prefix_append shared rest)
  simp [splitPrompt, this]

/-- DR-067: every built-in stage's system message is the shared opening, identical for all of
them, and the stage's own rules lead its first user message, ahead of the stage input. -/
@[dr_claim "DR-067.c1"]
theorem stages_share_system_message (shared rest : List Char) (ctx : List (List Char))
    (prompt : List Char) :
    builtinShared.all (·.2) = true ∧
    (firstMessages (shared ++ rest) shared ctx prompt).head? = some (.system, shared) ∧
    (firstMessages (shared ++ rest) shared ctx prompt).getLast? =
      some (.user, withStageRules (trimList rest) prompt) := by
  refine ⟨by decide, by simp [firstMessages, split_shared], ?_⟩
  simp only [firstMessages, split_shared, List.getLast?_concat]

/-- DR-067: the one-off repair call is split the same way. -/
@[dr_claim "DR-067.c2"]
theorem repair_split_same_way (shared rest prompt prev complaint : List Char) :
    repairMessages (shared ++ rest) shared prompt prev complaint =
      [(.system, shared), (.user, withStageRules (trimList rest) prompt), (.assistant, prev),
       (.user, complaint)] ∧
    (repairMessages (shared ++ rest) shared prompt prev complaint).take 1 =
      (firstMessages (shared ++ rest) shared [] prompt).take 1 := by
  simp [repairMessages, firstMessages, split_shared]

/-- DR-067: a configured prompt that begins with the shared opening is split the same way; one
that does not is sent whole as the system message, with no rules before the stage input. -/
@[dr_claim "DR-067.c3"]
theorem configured_prompt_split (full shared : List Char) (ctx : List (List Char))
    (prompt : List Char) :
    (shared.isPrefixOf full = true →
      splitPrompt full shared = (shared, trimList (full.drop shared.length))) ∧
    (shared.isPrefixOf full = false →
      firstMessages full shared ctx prompt =
        [(.system, full)] ++ ctx.map (fun m => (.context, m)) ++ [(.user, prompt)]) := by
  constructor
  · intro h; simp [splitPrompt, h]
  · intro h; simp [firstMessages, splitPrompt, h, withStageRules]

/-- `StageAgent.__init__`: the registry is `catalog_subset(*spec.tool_names)`, whatever the prompt. -/
@[py_mirror "logic.workflows.stages.StageAgent.__init__"]
def stageTools (toolNames : List String) (_template : List Char) : List String := toolNames

/-- DR-067: no stage is told anything different (the system message and the rules are the prompt,
split once, losing only the whitespace around the rules) or gets a different tool. -/
@[dr_claim "DR-067.c4"]
theorem split_loses_nothing (full shared : List Char) (tools : List String) (t t' : List Char) :
    (∃ rest, full = (splitPrompt full shared).1 ++ rest ∧
      (splitPrompt full shared).2 = trimList rest) ∧
    stageTools tools t = stageTools tools t' := by
  refine ⟨?_, rfl⟩
  by_cases h : shared.isPrefixOf full = true
  · obtain ⟨rest, hr⟩ := List.isPrefixOf_iff_prefix.mp h
    subst hr
    exact ⟨rest, by simp [split_shared]⟩
  · exact ⟨[], by simp [splitPrompt, h, trimList]⟩

/-! ### DR-020: minimal reasoning effort for classification -/

/-- Fact table: every call outside `logic.inference` that passes `reasoning_effort=` (recomputed
from `src/` by the differential tests). -/
def effortCallers : List String := ["logic.classifier.TaskClassifier.classify"]

/-- `ClassifierTuning.reasoning_effort`'s default. -/
def classifierDefaultEffort : String := "none"

/-- `TaskClassifier.__init__`: `tuning.reasoning_effort or None`. -/
@[py_mirror "logic.classifier.TaskClassifier.__init__"]
def classifierEffort (configured : String) : Option String :=
  if configured = "" then none else some configured

/-- DR-020: `TaskClassifier` sets `reasoning_effort="none"` on its one call (by default), and no
other caller sets it. -/
@[dr_claim "DR-020.c2"]
theorem only_classifier_sets_effort :
    classifierEffort classifierDefaultEffort = some "none" ∧
    effortCallers = ["logic.classifier.TaskClassifier.classify"] := by
  decide

inductive Source where
  | model | textScan | fallback
  deriving Repr, DecidableEq

/-- `TaskClassifier._read`, with `_read_json(text)` and `_scan(text)` of the stripped content and
`_scan` of the stripped reasoning given as their results. -/
@[py_mirror "logic.classifier.TaskClassifier._read"]
def classifierRead (content : String) (json scanContent : Option String) (reasoning : String)
    (scanReasoning : Option String) : String × Source :=
  let fromReasoning : String × Source :=
    if trimList reasoning.toList ≠ [] then
      match scanReasoning with
      | some t => (t, .textScan)
      | none => ("craft", .fallback)
    else ("craft", .fallback)
  if trimList content.toList ≠ [] then
    match json, scanContent with
    | some t, _ => (t, .model)
    | none, some t => (t, .textScan)
    | none, none => fromReasoning
  else fromReasoning

/-- DR-020: the reasoning-channel scan is the second line of defence: a tier read from the answer
always wins, and when the answer gives none, a tier named in the reasoning is used. -/
@[dr_claim "DR-020.c3"]
theorem reasoning_scan_second (content reasoning : String) (j s r : Option String) (t : String) :
    (trimList content.toList ≠ [] → j = some t → (classifierRead content j s reasoning r).1 = t) ∧
    ((trimList content.toList = [] ∨ (j = none ∧ s = none)) → trimList reasoning.toList ≠ [] →
      r = some t → classifierRead content j s reasoning r = (t, .textScan)) := by
  constructor
  · intro hc hj; subst hj; simp [classifierRead, hc]
  · intro hc hr hs; subst hs
    rcases hc with hc | ⟨hj, hs⟩
    · simp [classifierRead, hc, hr]
    · subst hj; subst hs; by_cases h : trimList content.toList = [] <;> simp [classifierRead, h, hr]

/-! ### DR-039: the Ollama client's parse errors -/

/-- DR-039: a body naming an XML syntax error or a tool call is `MalformedToolCallError`, whatever
the status; a context-length rejection that does not is `ProviderContextLengthError` (unless it is
a 413 marked as a rate limit, #43); anything
else stays a plain `InferenceError` (a connection failure never reaches this text check: it is
`InferenceTimeoutError`). -/
@[dr_claim "DR-039.c1"]
theorem parse_error_recognised (code : Nat) (body : List String) :
    (Retry.contains body ["xml syntax error", "tool call", "parsing tool", "parse tool"] = true →
      Retry.classifyOllama code body = .malformedToolCall) ∧
    (Retry.contains body ["xml syntax error", "tool call", "parsing tool", "parse tool"] = false →
      code ∈ Retry.contextCodes →
      Retry.contains body ["context", "num_ctx", "too long", "exceed"] = true →
      Retry.perMinute code body = false →
      Retry.classifyOllama code body = .contextOverflow) ∧
    Retry.classifyOllama 200 ["xml syntax error"] = .malformedToolCall := by
  refine ⟨fun h => by simp [Retry.classifyOllama, h], fun h hc h' hr => by
    simp [Retry.classifyOllama, h, hc, h', hr], by decide⟩

end AutoSE.AgentLoop
