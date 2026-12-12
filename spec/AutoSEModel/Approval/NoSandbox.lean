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

end AutoSE.Approval.NoSandbox
