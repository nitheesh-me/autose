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


/-! ## Routing reads replies, not tool results -/

/-- The text of some reply the model gave in `O`, or nothing. -/
def FromReplies (O : List Reply) (x : String) : Prop :=
  x = "" ∨ ∃ c, Reply.ok c ∈ O ∧ x = c.content

theorem addAssistant_last (m : Mem) (c : Completion) :
    (m.addAssistant c).lastContent = m.lastContent ∨ (m.addAssistant c).lastContent = c.content := by
  unfold Mem.addAssistant; split <;> simp

/-- A round leaves the draft it had, or this reply's text. -/
theorem step_last (cfg : Cfg) (r : Reply) (s : St) :
    (step cfg r s).st.mem.lastContent = s.mem.lastContent ∨
      ∃ c, r = .ok c ∧ (step cfg r s).st.mem.lastContent = c.content := by
  cases r <;> simp only [step] <;> (repeat' split) <;>
    simp_all [Step.st, Mem.addNudge, Mem.addToolResults] <;>
    first | exact addAssistant_last _ _ | skip

/-- The result a round ends the call with, if it does. -/
def Step.result? : Step → Option Result
  | .stop (.result res) _ => some res
  | _ => none

/-- A round that ends the call with a result returns the draft it had, or this reply's text. -/
theorem step_result (cfg : Cfg) (r : Reply) (s : St) :
    ∀ res, (step cfg r s).result? = some res →
      res.content = s.mem.lastContent ∨ ∃ c, r = .ok c ∧ res.content = c.content := by
  cases r <;> simp only [step] <;> (repeat' split) <;> simp [Step.result?] <;>
    (try split) <;> simp

theorem step_from (O : List Reply) (cfg : Cfg) (r : Reply) (s : St) (hr : r ∈ O)
    (hs : FromReplies O s.mem.lastContent) : FromReplies O (step cfg r s).st.mem.lastContent := by
  rcases step_last cfg r s with h | ⟨c, rfl, h⟩
  · rw [h]; exact hs
  · exact .inr ⟨c, hr, h⟩

theorem forced_from (O : List Reply) (rs : List Reply) (s : St) (hsub : ∀ r ∈ rs, r ∈ O)
    (hs : FromReplies O s.mem.lastContent) (res : Result) (h : (forced rs s).1 = .result res) :
    FromReplies O res.content := by
  unfold forced at h
  split at h
  · cases h
  · rename_i r rest
    split at h
    · rename_i c
      have hc : Reply.ok c ∈ O := hsub _ (List.mem_cons_self ..)
      split at h
      · cases h; simpa [Mem.addNudge] using hs
      · split at h
        · cases h; simpa [Mem.addNudge] using hs
        · cases h; exact .inr ⟨c, hc, rfl⟩
    · cases h
    · cases h

theorem iterate_from (cfg : Cfg) (O : List Reply) :
    ∀ (rs : List Reply) (s : St), (∀ r ∈ rs, r ∈ O) → FromReplies O s.mem.lastContent →
      ∀ res, (iterate cfg rs s).1 = .result res → FromReplies O res.content
  | [], s, _, hs, res, h => by
    unfold iterate at h; split at h <;> cases h; exact hs
  | r :: rs, s, hsub, hs, res, h => by
    have hr : r ∈ O := hsub r (List.mem_cons_self ..)
    have hb : FromReplies O (begin cfg s).mem.lastContent := by simpa [begin] using hs
    have hst := step_from O cfg r (begin cfg s) hr hb
    have hres := step_result cfg r (begin cfg s)
    unfold iterate at h
    split at h
    · cases h; exact hs
    · split at h
      · rename_i s' he
        rw [he] at hst
        exact iterate_from cfg O rs s' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hst res h
      · rename_i e s' he
        cases h
        rcases hres res (by rw [he]; rfl) with h1 | ⟨c, rfl, h1⟩
        · rw [h1]; exact hb
        · exact .inr ⟨c, hr, h1⟩
      · rename_i s' he
        rw [he] at hst
        exact forced_from O rs s' (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hst res h

/-- What an agent call returns as its content is the text of one of the model's own replies,
or nothing; never a tool's result. The staged runner routes on that content (`_judge`, the
verdict line and the ledger of a stage's reply), so tool output cannot change stage routing. -/
theorem call_content_from_replies (cfg : Cfg) (system : String) (ctx : List String)
    (firstUser : String) (oracle : List Reply) (res : Result)
    (h : (run cfg system ctx firstUser oracle).1 = .result res) :
    res.content = "" ∨ ∃ c, Reply.ok c ∈ oracle ∧ res.content = c.content :=
  iterate_from cfg oracle oracle _ (fun _ h => h) (.inl rfl) res h

/-- **DR-004.c8.** Tool output cannot widen what a stage may do: in every agent call, whatever
its tool results said, each request offers the stage's configured tools or none; whether a call
needs approval is decided by the policy's list and the tool's name alone; the output itself is
rendered inside a fence it cannot close; and the content a call returns, which the staged runner
routes on, is the text of one of the model's replies, never a tool result. -/
@[dr_claim "DR-004.c8"]
theorem tool_output_is_evidence :
    (∀ (cfg : Cfg) (system : String) (ctx : List String) (firstUser : String)
        (oracle : List Reply), offersOnly cfg (run cfg system ctx firstUser oracle).2.requests) ∧
    (∀ (p : AutoSE.Approval.Gate.Policy) (tool : String),
        p.requires tool = decide (tool ∈ p.tools)) ∧
    (∀ info body : List Char, ∃ n, 3 ≤ n ∧
      fenced info body = List.replicate n '`' ++ info ++ ['\n'] ++ body ++ ['\n'] ++
        List.replicate n '`' ∧ ¬ List.replicate n '`' <:+: body) ∧
    (∀ (cfg : Cfg) (system : String) (ctx : List String) (firstUser : String)
        (oracle : List Reply) (res : Result),
        (run cfg system ctx firstUser oracle).1 = .result res →
        res.content = "" ∨ ∃ c, Reply.ok c ∈ oracle ∧ res.content = c.content) :=
  ⟨fun cfg _ _ _ oracle => iterate_offers cfg oracle _ (by intro x hx; simp [start] at hx),
   fun _ _ => rfl, fenced_body_cannot_close, call_content_from_replies⟩

end AutoSE.AgentLoop
