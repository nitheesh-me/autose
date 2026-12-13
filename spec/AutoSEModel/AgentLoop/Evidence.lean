/-
DR-004.c8: tool output is evidence, not instructions. What a tool returns reaches the model only
as a tool result in the call's memory (`Mem.addToolResults`), and text AutoSE did not write is
fenced so it cannot close its block (`fenced_body_cannot_close`, the c901 amendment). Nothing a
result says reaches what decides permissions or approval: every request of an agent call offers
the stage's own tools or none (the forced answer), whatever the results were; and whether a call
needs approval is the policy's list and the tool's name. Stage routing reads the stage's reply
(the verdict line and the ledger, `deriveVerdict`), not tool results.
-/
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Memory
import AutoSEModel.Approval.Gate

namespace AutoSE.AgentLoop

/-- A tool list some request offered: the configured tools, or none. -/
def offersOnly (cfg : Cfg) (reqs : List (Option (List String))) : Prop :=
  ∀ x ∈ reqs, x = none ∨ x = some cfg.tools

/-- The state a round leaves, whatever it decided. -/
def Step.st : Step → St
  | .next s => s
  | .stop _ s => s
  | .force s => s

theorem step_requests (cfg : Cfg) (r : Reply) (s : St) :
    (step cfg r s).st.requests = s.requests := by
  cases r <;> simp only [step] <;> (repeat' split) <;> simp_all [Step.st]

theorem forced_offers (cfg : Cfg) (rs : List Reply) (s : St) (h : offersOnly cfg s.requests) :
    offersOnly cfg (forced rs s).2.requests := by
  unfold forced
  repeat' split
  all_goals
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    first | exact h x hx | (rcases hx with hx | rfl; exact h x hx; exact .inl rfl) | skip

theorem iterate_offers (cfg : Cfg) :
    ∀ (rs : List Reply) (s : St), offersOnly cfg s.requests →
      offersOnly cfg (iterate cfg rs s).2.requests
  | [], s, h => by
    unfold iterate; split
    · exact h
    · exact h
  | r :: rs, s, h => by
    have hb : offersOnly cfg (begin cfg s).requests := by
      intro x hx
      simp only [begin, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact h x hx
      · exact .inr rfl
    have hs := step_requests cfg r (begin cfg s)
    unfold iterate
    split
    · exact h
    · split
      · rename_i s' he; rw [he] at hs
        exact iterate_offers cfg rs s' (by simp only [Step.st] at hs; rw [hs]; exact hb)
      · rename_i e s' he; rw [he] at hs; simp only [Step.st] at hs ⊢; rw [hs]; exact hb
      · rename_i s' he; rw [he] at hs
        exact forced_offers cfg rs s' (by simp only [Step.st] at hs; rw [hs]; exact hb)

/-- **DR-004.c8.** Tool output cannot widen what a stage may do: in every agent call, whatever
its tool results said, each request offers the stage's configured tools or none; whether a call
needs approval is decided by the policy's list and the tool's name alone; and the output itself
is rendered inside a fence it cannot close. -/
@[dr_claim "DR-004.c8"]
theorem tool_output_is_evidence :
    (∀ (cfg : Cfg) (system : String) (ctx : List String) (firstUser : String)
        (oracle : List Reply), offersOnly cfg (run cfg system ctx firstUser oracle).2.requests) ∧
    (∀ (p : AutoSE.Approval.Gate.Policy) (tool : String),
        p.requires tool = decide (tool ∈ p.tools)) ∧
    (∀ info body : List Char, ∃ n, 3 ≤ n ∧
      fenced info body = List.replicate n '`' ++ info ++ ['\n'] ++ body ++ ['\n'] ++
        List.replicate n '`' ∧ ¬ List.replicate n '`' <:+: body) :=
  ⟨fun cfg _ _ _ oracle => iterate_offers cfg oracle _ (by intro x hx; simp [start] at hx),
   fun _ _ => rfl, fenced_body_cannot_close⟩

end AutoSE.AgentLoop
