/-
DR-012's gate, proved on the executor model (`AutoSEModel.Approval.Gate`).
-/
import AutoSEModel.Approval.Gate

namespace AutoSE.Approval.Gate

/-- The approving answer a gate gave, if it gave one. -/
def approves (gate : Option Gate) (r : Request) : Prop :=
  ∃ g d, gate = some g ∧ g r = .decides d ∧ d.approved = true

theorem decision_approved (gate : Option Gate) (r : Request)
    (h : (decisionOf gate r).approved = true) : approves gate r := by
  unfold decisionOf at h
  cases gate with
  | none => simp [Decision.deny] at h
  | some g =>
    simp only at h
    cases hg : g r with
    | decides d => rw [hg] at h; exact ⟨g, d, rfl, hg, h⟩
    | raises m => rw [hg] at h; simp [Decision.deny] at h

/-- The executor on a call to a gated tool it knows, with valid JSON. -/
theorem execute_gated (tools : List String) (policy : Policy) (gate : Option Gate) (call : Call)
    (ht : call.name ∈ tools) (hp : call.parseError = false)
    (hg : policy.requires call.name = true) :
    execute tools policy gate call =
      let r : Request := ⟨call.name, filtered call.args⟩
      let d := decisionOf gate r
      if d.approved then (⟨true, true, none⟩, (resolveApproval gate r).2 ++ runEvents call.name r.args)
      else (⟨false, false, some (denialResult call.name ((summary r.args).getD "{…}") d)⟩,
        (resolveApproval gate r).2) := by
  simp [execute, ht, hp, hg]

/-- **Non-bypass.** A gated tool's handler runs only when the gate the executor holds decided
yes for that very call (tool and filtered arguments), and the approving `approval_resolved`
event comes before it in the trace. With no gate (`None`, the default) it never runs. -/
@[dr_claim "DR-012.c3"]
theorem gated_handler_runs_only_after_yes (tools : List String) (policy : Policy)
    (gate : Option Gate) (call : Call) (hg : policy.requires call.name = true) (args : Args)
    (hr : Ev.handlerRan call.name args ∈ (execute tools policy gate call).2) :
    args = filtered call.args ∧ approves gate ⟨call.name, args⟩ ∧
    ∃ pre post reason, (execute tools policy gate call).2 =
      pre ++ [Ev.handlerRan call.name args] ++ post ∧
      Ev.approvalResolved call.name true reason ∈ pre := by
  by_cases ht : call.name ∈ tools
  · by_cases hp : call.parseError = false
    · rw [execute_gated tools policy gate call ht hp hg] at hr ⊢
      simp only at hr ⊢
      by_cases ha : (decisionOf gate ⟨call.name, filtered call.args⟩).approved = true
      · simp only [ha, if_true] at hr ⊢
        simp [resolveApproval, runEvents] at hr
        subst hr
        refine ⟨rfl, decision_approved _ _ ha, ?_⟩
        refine ⟨(resolveApproval gate ⟨call.name, filtered call.args⟩).2 ++
          [Ev.toolCalled call.name (filtered call.args)], [Ev.toolCompleted call.name],
          (decisionOf gate ⟨call.name, filtered call.args⟩).reason, ?_, ?_⟩
        · simp [runEvents]
        · simp [resolveApproval, ha]
      · simp only [ha] at hr; simp [resolveApproval] at hr
    · exfalso; revert hr; simp [execute, ht, hp]
  · exfalso; revert hr; simp [execute, ht]

/-- With no gate attached (`approval_gate=None`), a gated tool never runs. -/
theorem no_gate_never_runs (tools : List String) (policy : Policy) (call : Call)
    (hg : policy.requires call.name = true) (args : Args) :
    Ev.handlerRan call.name args ∉ (execute tools policy none call).2 := by
  intro h
  obtain ⟨_, ⟨g, _, hg', _⟩, _⟩ := gated_handler_runs_only_after_yes tools policy none call hg args h
  cases hg'

/-- **A denied call never reaches the handler**, and the model gets `denial_result` built from
the gate's decision (DR-012 step 3). -/
@[dr_claim "DR-012.c4"]
theorem denied_never_runs (tools : List String) (policy : Policy) (gate : Option Gate)
    (call : Call) (hg : policy.requires call.name = true)
    (hd : (decisionOf gate ⟨call.name, filtered call.args⟩).approved = false) :
    let out := execute tools policy gate call
    out.1.executed = false ∧ (∀ a, Ev.handlerRan call.name a ∉ out.2) ∧
    (call.name ∈ tools → call.parseError = false →
      out.1.denial = some (denialResult call.name ((summary (filtered call.args)).getD "{…}")
        (decisionOf gate ⟨call.name, filtered call.args⟩))) := by
  by_cases ht : call.name ∈ tools
  · by_cases hp : call.parseError = false
    · simp only [execute_gated tools policy gate call ht hp hg, hd]
      simp [resolveApproval]
    · simp [execute, ht, hp]
  · simp [execute, ht]

/-- **Both halves are recorded.** Every call to a gated tool that reaches the gate leaves
`approval_requested` (with the tool and its arguments) then `approval_resolved` (with the
answer and its reason) as the first two events, whatever the gate says — so an allowed call
is never invisible either. -/
@[dr_claim "DR-012.c5" "DR-044.c4"]
theorem request_and_answer_recorded (tools : List String) (policy : Policy) (gate : Option Gate)
    (call : Call) (hg : policy.requires call.name = true) (ht : call.name ∈ tools)
    (hp : call.parseError = false) :
    let r : Request := ⟨call.name, filtered call.args⟩
    let d := decisionOf gate r
    ∃ rest, (execute tools policy gate call).2 =
      .approvalRequested call.name r.args :: .approvalResolved call.name d.approved d.reason :: rest := by
  rw [execute_gated tools policy gate call ht hp hg]
  simp only
  by_cases ha : (decisionOf gate ⟨call.name, filtered call.args⟩).approved = true
  · simp [ha, resolveApproval]
  · simp [ha, resolveApproval]

/-- **The concrete call is surfaced.** Its summary is the exact command; for a page fetch or a
search with no command, the exact URL or query. (A fetch or search given an extra `command`
argument is summarised by it, but its handler then raises `TypeError`, so nothing runs.) -/
@[dr_claim "DR-012.c2"]
theorem summary_is_the_call (args : Args) :
    (∀ c, lookup args "command" = some (.str c) → strip c.toList ≠ [] →
      summary args = some (String.ofList (strip c.toList))) ∧
    (∀ u, summaryKey args "command" = none →
      lookup args "url" = some (.str u) → strip u.toList ≠ [] →
      summary args = some (String.ofList (strip u.toList))) ∧
    (∀ q, summaryKey args "command" = none → summaryKey args "url" = none →
      lookup args "query" = some (.str q) → strip q.toList ≠ [] →
      summary args = some (String.ofList (strip q.toList))) := by
  have key : ∀ k v, lookup args k = some (.str v) → strip v.toList ≠ [] →
      summaryKey args k = some (String.ofList (strip v.toList)) := by
    intro k v h hv; simp [summaryKey, h, hv]
  refine ⟨?_, ?_, ?_⟩
  · intro c h hc; simp [summary, summaryKeys, List.findSome?, key _ _ h hc]
  · intro u h1 h hu; simp [summary, summaryKeys, List.findSome?, h1, key _ _ h hu]
  · intro q h1 h2 h hq; simp [summary, summaryKeys, List.findSome?, h1, h2, key _ _ h hq]

/-- `denial_result` carries the decision's reason, stripped, whenever it is not blank. -/
theorem denial_carries_reason (tool shown : String) (d : Decision)
    (h : strip d.reason.toList ≠ []) :
    (strip d.reason.toList).IsInfix (denialResult tool shown d) := by
  simp only [denialResult, h, if_false]
  have mid : ∀ A B X C D : List Char, X <:+: A ++ (B ++ X ++ C) ++ D :=
    fun A B X C D => ⟨A ++ B, C ++ D, by simp⟩
  exact mid _ _ _ _ _

end AutoSE.Approval.Gate
