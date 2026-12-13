/-
DR-012 rules tied to the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Approval.Gate
import AutoSEModel.Py.Effects
import PyExtracted.Src.Logic.Common.Approval

namespace AutoSE.DR.DR_012

set_option maxRecDepth 100000 in
/-- The extracted `APPROVAL_REQUIRED_TOOLS` is the model's list. -/
theorem approval_tools_refine :
    Py.«logic».«common».«approval».«APPROVAL_REQUIRED_TOOLS» = AutoSE.Approval.Gate.approvalRequired := by
  decide +kernel

/-- DR-012.c1 on the extracted definitions: one set, `run_command`, `web_search` and `fetch_url`,
defined once, and `requires_approval` is membership in it, as the model's `requiresApproval`. -/
@[dr_claim "DR-012.c1"]
theorem extracted_requires_approval (t : String) :
    Py.«logic».«common».«approval».«APPROVAL_REQUIRED_TOOLS» = ["run_command", "web_search", "fetch_url"] ∧
    Py.«logic».«common».«approval».«requires_approval» t =
      pure (AutoSE.Approval.Gate.requiresApproval t) := by
  refine ⟨approval_tools_refine, ?_⟩
  simp [Py.«logic».«common».«approval».«requires_approval», approval_tools_refine,
    AutoSE.Approval.Gate.requiresApproval]

set_option maxRecDepth 100000 in
/-- The default policy and the stricter one, with the tools they gate. -/
theorem policies_eq :
    Py.«logic».«common».«approval».«ApprovalPolicy».«default» =
      pure { tools := ["run_command", "web_search", "fetch_url"] } ∧
    Py.«logic».«common».«approval».«ApprovalPolicy».«including_edits» =
      pure { tools := ["run_command", "web_search", "fetch_url", "write_file", "edit_file"] } := by
  constructor
  · simp only [Py.«logic».«common».«approval».«ApprovalPolicy».«default», approval_tools_refine]; rfl
  · unfold Py.«logic».«common».«approval».«ApprovalPolicy».«including_edits»
    rw [approval_tools_refine]
    have : Py.dedup (AutoSE.Approval.Gate.approvalRequired ++ Py.«logic».«common».«approval».«EDIT_APPROVAL_TOOLS») =
      ["run_command", "web_search", "fetch_url", "write_file", "edit_file"] := by decide +kernel
    rw [this]

set_option maxRecDepth 100000 in
/-- The extracted `ApprovalPolicy.requires`, for the default and the stricter policy. -/
theorem extracted_policy_requires (t : String) :
    (do let p ← Py.«logic».«common».«approval».«ApprovalPolicy».«default»
        Py.«logic».«common».«approval».«ApprovalPolicy».«requires» p t) =
      pure (AutoSE.Approval.Gate.requiresApproval t) ∧
    (do let p ← Py.«logic».«common».«approval».«ApprovalPolicy».«including_edits»
        Py.«logic».«common».«approval».«ApprovalPolicy».«requires» p t) =
      pure (AutoSE.Approval.Gate.requiresApproval t || decide (t = "write_file") || decide (t = "edit_file")) := by
  obtain ⟨h1, h2⟩ := policies_eq
  rw [h1, h2]
  simp only [pure_bind, Py.«logic».«common».«approval».«ApprovalPolicy».«requires»,
    AutoSE.Approval.Gate.requiresApproval, AutoSE.Approval.Gate.approvalRequired]
  constructor
  · congr 1
    simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
  · congr 1
    simp only [List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false]
    simp [Bool.or_assoc]

/-- DR-012.c1, DR-025.c1 and DR-024.c10 on the extracted `ApprovalPolicy`: the default policy gates
exactly the one shared set (the model's `requiresApproval`), so `git_status`, `git_diff` and
`git_log` are not gated; the stricter one a workspace opts into adds `write_file` and `edit_file`,
as a policy value of its own, not a change to the shared set. -/
@[dr_claim "DR-012.c1" "DR-025.c1" "DR-024.c10"]
theorem extracted_policies (t : String) :
    (do let p ← Py.«logic».«common».«approval».«ApprovalPolicy».«default»
        Py.«logic».«common».«approval».«ApprovalPolicy».«requires» p t) =
      pure (AutoSE.Approval.Gate.requiresApproval t) ∧
    (t ∈ ["git_status", "git_diff", "git_log"] →
      (do let p ← Py.«logic».«common».«approval».«ApprovalPolicy».«default»
          Py.«logic».«common».«approval».«ApprovalPolicy».«requires» p t) = pure false) ∧
    (do let p ← Py.«logic».«common».«approval».«ApprovalPolicy».«including_edits»
        Py.«logic».«common».«approval».«ApprovalPolicy».«requires» p t) =
      pure (AutoSE.Approval.Gate.requiresApproval t || decide (t = "write_file") ||
        decide (t = "edit_file")) := by
  obtain ⟨h1, h2⟩ := extracted_policy_requires t
  refine ⟨h1, fun ht => ?_, h2⟩
  rw [h1]; congr 1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> decide

section
open Py Py.Effects

abbrev AReq := Py.«logic».«common».«approval».«ApprovalRequest»
/-- An argument's text when it is a string with something besides whitespace, stripped. -/
def strNE : Value → Option String
  | .str s => if Py.Str.strip s = "" then none else some (Py.Str.strip s)
  | _ => none

/-- The first of `_SUMMARY_KEYS` whose argument is such a string, stripped. -/
def firstKey (r : AReq) : Option String :=
  Py.«logic».«common».«approval».«_SUMMARY_KEYS».findSome? fun k => strNE (r.arguments.getD k .none)

/-- The loop state of `summary`, one step. -/
abbrev SStep := ForInStep (Option String × Value)

/-- What one step gives: the argument's stripped text, or it goes on. -/
def SStepQ (v0 : Value) : SStep → Prop
  | .done (some x, _) => strNE v0 = some x
  | .done (none, _) => False
  | .yield (o, _) => o = none ∧ strNE v0 = none

/-- One step of the loop over `_SUMMARY_KEYS`. -/
theorem summary_step (v : Value) :
    Triple (fun _ => True) (do
      let d ← (do
        let v3 ← (if v.isa "str" = true then (do
            let v2 ← (do let v1 ← (fromValue v : M String); pure (Py.Str.strip v1)); pure (toValue v2))
          else pure (toValue (v.isa "str")))
        Py.__bool__ v3)
      if d = true then (do
          let s ← (do let v4 ← (fromValue v : M String); pure (Py.Str.strip v4))
          pure (ForInStep.done (some s, v)))
      else pure (ForInStep.yield ((none : Option String), v)) : M SStep) (SStepQ v) (fun _ => True) := by
  by_cases hs : v.isa "str" = true
  · simp only [hs, ite_true, bind_assoc, pure_bind, Py.bool_value]
    refine triple_bind (triple_fromValue_string v) fun s hv => ?_
    subst hv
    by_cases he : Py.Str.strip s = ""
    · have : (toValue (Py.Str.strip s)).truthy = false := by simp [toValue, Value.truthy, he]
      simp only [this, Bool.false_eq_true, ite_false]
      exact triple_pure _ ⟨rfl, by simp [strNE, he]⟩
    · have : (toValue (Py.Str.strip s)).truthy = true := by simp [toValue, Value.truthy, he]
      simp only [this, ite_true]
      refine triple_bind (triple_fromValue_string _) fun s' hs' => triple_pure _ ?_
      cases hs'; simp [SStepQ, strNE, he]
  · have hb : (v.isa "str") = false := by simpa using hs
    simp only [hb, Bool.false_eq_true, ite_false, pure_bind, Py.bool_value]
    refine triple_pure _ ⟨rfl, ?_⟩
    cases v <;> simp_all [strNE, Value.isa, Value.typeName]

/-- DR-012.c2 on the extracted `ApprovalRequest.summary`: the user is shown the concrete call. When
any of `command`, `url`, `query`, `path` holds a string with something besides whitespace, the
summary is the first such, stripped (the exact shell command, URL, query or path), whatever the
oracle answers. -/
@[dr_claim "DR-012.c2"]
theorem summary_first (r : AReq) (x : String) (h : firstKey r = some x) :
    Triple (fun _ => True) (Py.«logic».«common».«approval».«ApprovalRequest».«summary» r)
      (· = x) (fun _ => True) := by
  unfold Py.«logic».«common».«approval».«ApprovalRequest».«summary»
  simp only []
  let keys := Py.«logic».«common».«approval».«_SUMMARY_KEYS»
  let g : String → Value := fun k => r.arguments.getD k .none
  let Inv : List String → Option String × Value → Prop := fun done st => match st.1 with
    | none => ∀ k ∈ done, strNE (g k) = none
    | some y => done = keys ∧ keys.findSome? (fun k => strNE (g k)) = some y
  refine triple_bind (Q := fun st : Option String × Value => st.1 = some x)
    (triple_weaken (triple_forIn_prefix _ keys Inv ?_ _ (by simp [Inv])) (fun st hst => ?_)
      (fun _ h => h)) fun st hst => ?_
  · intro done k rest st hsplit hinv
    refine triple_weaken (summary_step (g k)) (fun step hq => ?_) (fun _ h => h)
    have hpre : ∀ k' ∈ done, strNE (g k') = none := by
      cases ho : st.1 with
      | none => simp only [Inv, ho] at hinv; exact hinv
      | some y =>
        simp only [Inv, ho] at hinv
        have := congrArg List.length (hinv.1 ▸ hsplit)
        simp at this
    rcases step with ⟨o, v⟩ | ⟨o, v⟩
    · cases o with
      | none => exact hq.elim
      | some y =>
        refine ⟨rfl, ?_⟩
        rw [← hsplit, List.findSome?_append, List.findSome?_eq_none_iff.mpr hpre]
        have hq' : strNE (g k) = some y := hq
        simp [hq']
    · obtain ⟨rfl, hn⟩ := hq
      show ∀ k' ∈ done ++ [k], _
      intro k' hk'
      rcases List.mem_append.mp hk' with h' | h'
      · exact hpre k' h'
      · simp at h'; subst h'; exact hn
  · cases ho : st.1 with
    | none =>
      simp only [Inv, ho] at hst
      have : keys.findSome? (fun k => strNE (g k)) = none := List.findSome?_eq_none_iff.mpr hst
      exact absurd (h.symm.trans this) (by simp)
    | some y =>
      simp only [Inv, ho] at hst
      have := hst.2.symm.trans h
      rw [this]
  · rw [hst]
    exact triple_pure _ rfl

end

section
open Py Py.Effects

/-- DR-044.c1 on the extracted `denial_result`: the reason the user gave with a refusal goes back to
the model, in the result it receives (`Reason: …`), whatever the oracle answers. -/
@[dr_claim "DR-044.c1"]
theorem denial_carries_reason (req : AReq) (d : Py.«logic».«common».«approval».«ApprovalDecision»)
    (w w' : World) (r : String)
    (h : Py.run (Py.«logic».«common».«approval».«denial_result» req d) w = some (.ok r, w'))
    (hr : Py.Str.strip d.reason ≠ "") :
    (" Reason: " ++ Py.Str.strip d.reason ++ ".").toList <:+: r.toList := by
  unfold Py.«logic».«common».«approval».«denial_result» at h
  simp only [Py.bool_string, run_bind, run_pure, pure_bind] at h
  cases hs : Py.run (Py.«logic».«common».«approval».«ApprovalRequest».«summary» req) w with
  | none => simp [hs] at h
  | some p =>
    obtain ⟨rs, w1⟩ := p
    cases rs with
    | error e => simp [hs] at h
    | ok s =>
      simp only [hs, Option.some.injEq, Prod.mk.injEq, Except.ok.injEq] at h
      obtain ⟨rfl, -⟩ := h
      have ht : Py.truthy (Py.Str.strip d.reason) = true := by simpa [Py.truthy, Truthy.truthy] using hr
      simp only [ht, ite_true]
      exact ⟨("Denied: the user did not approve this '" ++ req.tool_name ++ "' call (" ++ s ++ ").").toList,
        " The call was not executed. Do not retry it unchanged — proceed another way, or explain what you need approved and why.".toList, by simp⟩

end

end AutoSE.DR.DR_012
