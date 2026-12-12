/-
DR-053: YOLO Mode in the Dashboard.

Every rule of the DR as a named `Prop` over the bridge's approval model
(`AutoSEModel.Approval.Bridge`), each quoting the sentence it states, and the headline `spec`.

Not modelled here: what the page shows ("Turning it **on** asks for confirmation …", the red
banner, frame and switch), browser rendering that waits for the dashboard page model (registered
out of scope in `spec/claims/DR-053.toml`); the Context, and "Long autonomous runs no longer stall",
a statement of value.
-/
import AutoSEModel.Approval.BridgeClaims
import AutoSEModel.Approval.Facts

namespace AutoSE.DR.DR_053
open AutoSE.Approval AutoSE.Approval.Bridge
open AutoSE.Approval.Gate (Decision)

/-- "On, every approval and every plan review in every open session is answered yes at once, and
what is already waiting is answered when it turns on." -/
def onAnswersEverything : Prop :=
  ∀ (url : Url) (b : Bridge),
    (∀ live r, b.yolo = true → live.unattended = false → live.stopped = false →
      askDecide url b live r = some (Decision.allow yoloReason)) ∧
    (∀ live, b.yolo = true → live.unattended = false → reviewDecide b live = some true) ∧
    (∀ l ∈ b.lives, l.unattended = false → ∀ q ∈ l.pending, q.decision = none →
      ∃ l' ∈ (setYolo b true).lives, l'.id = l.id ∧
        { q with decision := some (Decision.allow yoloReason) } ∈ l'.pending) ∧
    (∀ l ∈ b.lives, l.unattended = false → ∀ p, l.plan = some p → p.decision = none →
      ∃ l' ∈ (setYolo b true).lives, l'.id = l.id ∧ l'.plan = some ⟨some true⟩)

/-- "Off, everything asks again; standing allowances (DR-048, DR-052) are untouched either
way." -/
def offAsksAgain : Prop :=
  ∀ (url : Url) (b : Bridge) (e : Bool),
    (setYolo b e).ws = b.ws ∧
    (setYolo b e).lives.map (·.allowances) = b.lives.map (·.allowances) ∧
    (∀ live r, live.stopped = false → live.unattended = false →
      standingFor url r (rulesFor b live) = none → askDecide url (setYolo b false) live r = none)

/-- "It is **never saved**: every dashboard start begins with it off." -/
def neverSaved : Prop :=
  (∀ lives ws, (init lives ws).yolo = false) ∧
  Facts.yoloAssignments.lookup "__init__" = some "False" ∧
  Facts.yoloAssignments.map (·.1) = ["__init__", "set_yolo"] ∧ Facts.yoloModules = ["gui.bridge"]

/-- "Scheduled and watched runs (DR-047) are not covered: nobody chose this for them, so their
calls are still refused." -/
def unattendedNotCovered : Prop :=
  ∀ (url : Url) (b : Bridge) (live : Live) (r : Req), live.unattended = true →
    askDecide url { b with yolo := true } live r = askDecide url { b with yolo := false } live r ∧
    (live.stopped = false →
      askDecide url { b with yolo := true } live r = some (Decision.deny unattendedReason)) ∧
    reviewDecide { b with yolo := true } live = none ∧
    (∀ e, ∀ l ∈ b.lives, l.unattended = true → l ∈ (setYolo b e).lives)

/-- "Every call still goes through the executor and is recorded as an event, with the answer
\"YOLO mode: the user lets every call run without asking\"." -/
def recorded : Prop :=
  yoloReason = "YOLO mode: the user lets every call run without asking" ∧
  ∀ (url : Url) (b : Bridge) (live : Live) (r : Req) (tools : List String)
    (policy : Gate.Policy) (call : Gate.Call),
    b.yolo = true → live.unattended = false → live.stopped = false →
    policy.requires call.name = true → call.name ∈ tools → call.parseError = false →
    ∀ (gate : Gate.Gate), (∀ rq, gate rq = .decides ((askDecide url b live r).getD default)) →
    askDecide url b live r = some (Decision.allow yoloReason) ∧
    ∃ rest, (Gate.execute tools policy (some gate) call).2 =
      .approvalRequested call.name (Gate.filtered call.args) ::
      .approvalResolved call.name true yoloReason :: rest

/-- "With it on, a model can delete files, push, or reach the network unasked.": every gated
call in an attended run that is not stopping is allowed without a person, whatever it is. -/
def unaskedWhenOn : Prop :=
  ∀ (url : Url) (b : Bridge) (live : Live) (r : Req), b.yolo = true →
    live.unattended = false → live.stopped = false → (askDecide url b live r).isSome ∧
    (askDecide url b live r).map (·.approved) = some true

/-- DR-053 decides that one dashboard switch, never saved, answers yes to every question in
attended sessions while it is on, records each answer, and leaves standing allowances and
unattended runs as they are. -/
def spec : Prop :=
  onAnswersEverything ∧ offAsksAgain ∧ neverSaved ∧ unattendedNotCovered ∧ recorded ∧
  unaskedWhenOn

theorem unasked_when_on : unaskedWhenOn := by
  intro url b live r hy hu hs
  rw [(yolo_answers_everything url b).1 live r hy hu hs]
  simp [Decision.allow]

/-- **DR-053.c7.** With it on, every call in an attended run is allowed unasked. -/
@[dr_claim "DR-053.c7"]
theorem unasked_when_on_claim : unaskedWhenOn := unasked_when_on

/-- **DR-053**, the headline. -/
@[dr_claim "DR-053"]
theorem holds : spec :=
  ⟨yolo_answers_everything, yolo_leaves_allowances,
   ⟨yolo_starts_off, Facts.yolo_only_in_memory⟩,
   fun url b live r hu => ⟨(yolo_skips_unattended url b live r hu).1,
     fun hs => by simp [askDecide, hs, hu], (yolo_skips_unattended url b live r hu).2⟩,
   ⟨rfl, fun url b live r tools policy call hy hu hs hg ht hp gate hgate =>
     yolo_recorded url b live r tools policy call hy hu hs hg ht hp gate hgate⟩,
   unasked_when_on⟩

end AutoSE.DR.DR_053
