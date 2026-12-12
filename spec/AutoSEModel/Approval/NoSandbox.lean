/-
Without a sandbox, no allowance admits a `run_command` call (DR-048 and DR-086 as amended for
GHSA-29vr-ww96-qrqg). Where commands do not run in a sandbox (`Url.sandboxed = false`, the model
of `commands_confined()`), the shell check is the only confinement and cannot recognise every
command that reaches outside the workspace, so every command is put to the person: `offer_for`
offers no standing yes, `standing_for` finds none whatever is held, the terminal asks and its
"always" adds nothing, and the dashboard parks the call for the person. Auto-approval (`--yes`,
`b.yolo`) is the person's explicit choice and is not an allowance; it is left as it is.
-/
import AutoSEModel.Approval.Tui

namespace AutoSE.Approval.NoSandbox
open AutoSE.Approval
open AutoSE.Approval.Gate (Decision)

/-- Without a sandbox `offer_for` gives a command no standing yes, with its reason. -/
theorem no_offer (url : Url) (r : Req) (hs : url.sandboxed = false)
    (ht : r.tool = "run_command") : offerFor url r = .error .noSandbox := by
  simp [offerFor, hs, ht]

/-- **DR-048.c15.** Without a sandbox, no allowance admits a `run_command` call: for every
call, every list of held allowances, and every URL oracle, `standing_for` finds none. -/
@[dr_claim "DR-048.c15"]
theorem no_allowance_admits_a_command (url : Url) (r : Req) (held : List Allow)
    (hs : url.sandboxed = false) (ht : r.tool = "run_command") :
    standingFor url r held = none := by
  simp [standingFor, no_offer url r hs ht]

/-- **DR-086.c11.** Without a sandbox, no standing allowance covers a command: every
`run_command` call is put to the person. In the terminal, a call that is not stopped is asked,
whatever the session's and the workspace's rules hold, and "always" (`a`) runs it once and
keeps nothing. In the dashboard, a call in a watched run that is not stopped and not under
`--yes` is parked for the person, whatever the session's and the workspace's rules hold. -/
@[dr_claim "DR-086.c11"]
theorem every_command_asks (url : Url) (hs : url.sandboxed = false) :
    (∀ (g : Tui.TuiGate) (wsNow : List Allow) (r : Req) (ans : Option String) (stopNow : Bool),
        r.tool = "run_command" → (Tui.request url g false wsNow r ans stopNow).2.2 = true) ∧
    (∀ (g : Tui.TuiGate) (r : Req), r.tool = "run_command" →
        Tui.decide url g r "a" =
          (Decision.allow "the user approved this call", g, .onceNote .noSandbox)) ∧
    (∀ (b : Bridge.Bridge) (live : Bridge.Live) (r : Req), r.tool = "run_command" →
        live.stopped = false → b.yolo = false → live.unattended = false →
        Bridge.askDecide url b live r = none) := by
  refine ⟨fun g wsNow r ans stopNow ht => ?_, fun g r ht => ?_, fun b live r ht h1 h2 h3 => ?_⟩
  · simp only [Tui.request, Bool.false_eq_true, ↓reduceIte,
      no_allowance_admits_a_command url r _ hs ht]
    cases ans with
    | none => rfl
    | some a => cases stopNow <;> rfl
  · exact Tui.always_without_offer_runs_once url g r _ (no_offer url r hs ht)
  · simp [Bridge.askDecide, h1, h2, h3, no_allowance_admits_a_command url r _ hs ht]

/-- **DR-048.c16.** A rule written by hand is checked against the command's text alone: the
same rule is accepted (or refused) with or without a sandbox, so it is kept; and once there is
a sandbox, the rule covers its command again. -/
@[dr_claim "DR-048.c16"]
theorem rules_kept_without_a_sandbox (url : Url) (tool pattern : String) :
    allowanceForRule url tool pattern = allowanceForRule { url with sandboxed := true } tool pattern ∧
    (∀ (r : Req) (held : List Allow), url.sandboxed = true →
        standingFor url r held = standingFor { url with sandboxed := false } r held ∨
          r.tool = "run_command") := by
  refine ⟨rfl, fun r held hs => ?_⟩
  by_cases ht : r.tool = "run_command"
  · exact Or.inr ht
  · left
    have h1 : offerFor url r = textOffer url r := by simp [offerFor, ht]
    have h2 : offerFor { url with sandboxed := false } r = textOffer url r := by
      simp [offerFor, ht]; rfl
    simp only [standingFor, h1, h2]

/-- The witnesses: `pytest -q` held as a session rule and as a workspace rule is asked without a
sandbox and runs unasked with one; a page fetch keeps its allowance either way. -/
theorem witnesses :
    let off : Url := { hostOf := fun _ => none, hostOk := fun _ => false, sandboxed := false }
    let on : Url := { hostOf := fun _ => none, hostOk := fun _ => false, sandboxed := true }
    let r : Req := ⟨"run_command", some "pytest -q", none, none⟩
    let rules := [⟨"run_command", "pytest -q"⟩]
    (Tui.request off { always := rules } false rules r none).2.2 = true ∧
    (Tui.request on { always := rules } false rules r none).2.2 = false ∧
    standingFor off ⟨"web_search", none, none, none⟩ [⟨"web_search", ""⟩] =
      some ⟨"web_search", ""⟩ := by
  decide +kernel

/-! ## The dashboard answers no waiting command by a rule (DR-086.c11) -/

namespace Dash
open AutoSE.Approval.Bridge

/-- The decision of every waiting `run_command` call other than `pid`, session by session: what
nothing but the person may change. -/
def cmdView (pid : Nat) (ps : List Pending) : List (Nat × Option Decision) :=
  (ps.filter (fun q => q.req.tool == "run_command" && q.id != pid)).map (fun q => (q.id, q.decision))

def view (pid : Nat) (b : Bridge) : List (Nat × List (Nat × Option Decision)) :=
  b.lives.map (fun l => (l.id, cmdView pid l.pending))

theorem answerIf_view (pid : Nat) (p : Pending → Bool) (d : Decision) :
    ∀ ps : List Pending, (∀ q ∈ ps, p q = true → q.req.tool = "run_command" → q.id = pid) →
      cmdView pid (answerIf p d ps) = cmdView pid ps
  | [], _ => rfl
  | q :: qs, h => by
    have ih := answerIf_view pid p d qs (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold cmdView answerIf at ih ⊢
    simp only [List.map_cons, List.filter_cons]
    by_cases hp : p q = true
    · by_cases ht : q.req.tool = "run_command"
      · have hi := h q (List.mem_cons_self ..) hp ht
        simp only [hp, if_true, ht, hi, bne_self_eq_false, Bool.and_false, beq_self_eq_true,
          Bool.false_eq_true]
        exact ih
      · have hf : (q.req.tool == "run_command") = false := by simpa using ht
        simp only [hp, if_true, hf, Bool.false_and, Bool.false_eq_true]
        exact ih
    · simp only [hp, Bool.false_eq_true, if_false]
      split <;> simp [ih]

theorem updLive_view (pid : Nat) (b : Bridge) (lid : Nat) (f : Live → Live)
    (hf : ∀ l, (f l).id = l.id ∧ cmdView pid (f l).pending = cmdView pid l.pending) :
    view pid (updLive b lid f) = view pid b := by
  unfold view updLive
  simp only [List.map_map]
  apply List.map_congr_left
  intro l _
  by_cases h : l.id = lid
  · simp [h, (hf l).1, (hf l).2]
  · simp [h]

theorem keep_view (pid : Nat) (b : Bridge) (lid : Nat) : view pid (keep b lid) = view pid b := by
  unfold keep; split <;> rfl

theorem allow_view (pid : Nat) (b : Bridge) (lid : Nat) (F : Live → List Allow) :
    view pid (updLive b lid (fun l => { l with allowances := F l })) = view pid b :=
  updLive_view pid b lid _ (fun _ => ⟨rfl, rfl⟩)

theorem answer_pid_view (pid : Nat) (b : Bridge) (lid : Nat) (d : Decision) :
    view pid (updLive b lid (fun l => { l with pending := answerIf (·.id == pid) d l.pending })) =
      view pid b :=
  updLive_view pid b lid _ (fun l => ⟨rfl, answerIf_view pid _ d l.pending
    (fun q _ hq _ => by simpa using hq)⟩)

/-- Without a sandbox, a pending call a rule covers is never a `run_command` call. -/
theorem covered_not_command (url : Url) (hs : url.sandboxed = false) (rules : List Allow)
    (q : Pending) (h : (standingFor url q.req rules).isSome = true) :
    q.req.tool ≠ "run_command" := by
  intro ht
  rw [no_allowance_admits_a_command url q.req rules hs ht] at h
  cases h

theorem covered_view (url : Url) (hs : url.sandboxed = false) (pid : Nat) (b : Bridge)
    (lid : Nat) (rules : List Allow) (d : Decision) :
    view pid (updLive b lid (fun l => { l with pending := (answerIf
      (fun q => q.decision == none && (standingFor url q.req rules).isSome) d l.pending) })) =
      view pid b :=
  updLive_view pid b lid _ (fun l => ⟨rfl, answerIf_view pid _ d l.pending (fun q _ hq ht => by
    simp only [Bool.and_eq_true] at hq
    exact absurd ht (covered_not_command url hs rules q hq.2))⟩)

theorem covered_other_view (url : Url) (hs : url.sandboxed = false) (pid : Nat) (b : Bridge)
    (lid : Nat) (rules : List Allow) (d : Decision) :
    view pid (updLive b lid (fun l => { l with pending := (answerIf
      (fun q => q.id != pid && q.decision == none && (standingFor url q.req rules).isSome) d
        l.pending) })) = view pid b :=
  updLive_view pid b lid _ (fun l => ⟨rfl, answerIf_view pid _ d l.pending (fun q _ hq ht => by
    simp only [Bool.and_eq_true] at hq
    exact absurd ht (covered_not_command url hs rules q hq.2))⟩)

theorem every_covered_view (url : Url) (hs : url.sandboxed = false) (pid : Nat) (c : Bridge)
    (R : Live → List Allow) (d : Decision) :
    view pid { c with lives := c.lives.map (fun one => { one with pending := (answerIf
      (fun q => q.decision == none && (standingFor url q.req (R one)).isSome) d one.pending) }) } =
      view pid c := by
  unfold view
  simp only [List.map_map]
  apply List.map_congr_left
  intro one _
  simp only [Function.comp]
  rw [answerIf_view pid _ d one.pending (fun q _ hq ht => by
    simp only [Bool.and_eq_true] at hq
    exact absurd ht (covered_not_command url hs (R one) q hq.2))]

/-- **DR-086.c11 (dashboard, the rule paths).** Without a sandbox, adding a rule by hand, for the
session or for the workspace, answers no waiting `run_command` call: every such call keeps the
decision it had (none, while it waits for the person). -/
@[dr_claim "DR-086.c11"]
theorem add_allowance_answers_no_command (url : Url) (hs : url.sandboxed = false) (b b' : Bridge)
    (lid pid : Nat) (tool pattern scope : String)
    (h : addAllowance url b lid tool pattern scope = .ok b') : view pid b' = view pid b := by
  simp only [addAllowance] at h
  split at h
  · contradiction
  split at h
  · contradiction
  split at h
  · simp only [addWorkspace] at h
    split at h
    · contradiction
    injection h with h
    subst h
    rw [every_covered_view url hs]
    split
    · split
      · exact (keep_view _ _ _).trans (allow_view _ _ _ _)
      · rfl
    · rfl
  · split at h
    · contradiction
    split at h
    · contradiction
    split at h
    · injection h with h
      subst h
      exact (keep_view _ _ _).trans (allow_view _ _ _ _)
    · injection h with h
      subst h
      rw [covered_view url hs, keep_view, allow_view]

/-- **DR-086.c11 (dashboard, the card).** Without a sandbox, "Always allow" on a waiting
`run_command` call is refused ("this call can only be allowed once"), and any answer to a call
leaves every other waiting `run_command` call as it was. -/
@[dr_claim "DR-086.c11"]
theorem resolve_answers_no_other_command (url : Url) (hs : url.sandboxed = false) (b : Bridge)
    (pid : Nat) (approved : Bool) (reason scope : String) :
    (∀ (h : Live) (r : Req), holderOf b pid = some h →
        (h.pending.find? (·.id == pid)).map (·.req) = some r → r.tool = "run_command" →
        (resolveApproval url b pid true reason "session").toOption = none) ∧
    (∀ b', resolveApproval url b pid approved reason scope = .ok b' → view pid b' = view pid b) := by
  refine ⟨fun h r hh hr ht => ?_, fun b' hb => ?_⟩
  · have hof : offerFor url (((h.pending.find? (·.id == pid)).map (·.req)).getD default) =
        .error .noSandbox := by
      rw [hr]; exact no_offer url r hs ht
    simp only [resolveApproval, hh, hof]
    (repeat' split) <;> first | rfl | simp_all
  · simp only [resolveApproval] at hb
    split at hb
    · contradiction
    split at hb
    · contradiction
    split at hb
    · contradiction
    split at hb
    · contradiction
    split at hb
    · contradiction
    rename_i std _
    cases std with
    | none =>
      simp only at hb
      injection hb with hb
      subst hb
      exact answer_pid_view _ _ _ _
    | some every =>
      simp only at hb
      split at hb
      · injection hb with hb
        subst hb
        rw [answer_pid_view, keep_view, allow_view]
      · injection hb with hb
        subst hb
        rw [covered_other_view url hs, answer_pid_view, keep_view, allow_view]

end Dash

end AutoSE.Approval.NoSandbox
