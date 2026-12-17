/-
Desktop notifications and the tab-title count (DR-043, with DR-045's plans), as the dashboard's
page scripts decide them: `notifyActive` and `setTitleCount` in `src/gui/static/notify.js`,
`notifyAbout` and `renderWaitingCount` in `src/gui/static/app.js`, and which event frames call
`notifyAbout`. The functions are checked against the scripts run in node, and the tables
against the sources, by `tests/model/test_differential_notify.py`. The server's API routes are
read from `src/gui/server.py` by the same tests.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Notify

/-- `Notification.permission`. -/
inductive Permission where
  | default | granted | denied
  deriving DecidableEq, Repr

/-- `notifyActive()`: the browser has notifications, the person turned them on (`localStorage`
says "on"), and the browser granted permission. -/
def notifyActive (supported wanted : Bool) (perm : Permission) : Bool :=
  supported && wanted && perm == .granted

/-- `notifyAbout`'s test: the page is hidden, the session is not the one on screen, or (for a
call marked `always`) the window does not have focus. -/
def elsewhere (hidden focusedHere always hasFocus : Bool) : Bool :=
  hidden || !focusedHere || (always && !hasFocus)

/-- Whether `notifyAbout` raises a notification (`raiseNotification` returns at once unless
`notifyActive()`). -/
def raises (supported wanted : Bool) (perm : Permission)
    (hidden focusedHere always hasFocus : Bool) : Bool :=
  elsewhere hidden focusedHere always hasFocus && notifyActive supported wanted perm

/-- `setTitleCount(count)`: "(n) AutoSE" when something waits, else "AutoSE". -/
def titleFor (count : Nat) (base : String := "AutoSE") : String :=
  if count > 0 then "(" ++ toString count ++ ") " ++ base else base

/-- `renderWaitingCount()`: pending approvals, held queues with requests in them, and plans
waiting for review (DR-045). -/
def waitingCount (approvals held plans : Nat) : Nat := approvals + held + plans

/-- The event frames whose handler calls `notifyAbout`, each with whether the call is `urgent`
(stays until dismissed) and `always` (raised for a visible but unfocused window). -/
def notifyFrames : List (String × Bool × Bool) :=
  [("turn", false, false), ("failed", false, false), ("approval", true, true),
   ("queue", false, false), ("plan_review", true, true), ("automation", false, false)]

/-- The dashboard server's API routes, GET then POST (`src/gui/server.py`). -/
def apiRoutes : List String :=
  ["/api/events", "/api/state", "/api/sessions", "/api/changes", "/api/steps", "/api/doctor",
   "/api/files", "/api/file", "/api/providers", "/api/settings", "/api/automation",
   "/api/processes", "/api/prompt", "/api/allowances", "/api/yolo", "/api/plan",
   "/api/plan-review", "/api/queue", "/api/interrupt", "/api/approval", "/api/model",
   "/api/context", "/api/tier", "/api/undo", "/api/clear", "/api/session", "/api/reload",
   "/api/connect", "/api/providers", "/api/settings", "/api/automation", "/api/processes"]

/-- The network calls `notify.js` makes (`fetch`, `XMLHttpRequest`, `WebSocket`, `EventSource`,
`sendBeacon`): none. -/
def notifyNetworkCalls : List String := []

/-- Does `sub` occur in `s`? -/
def hasInfix (sub s : String) : Bool :=
  (List.range (s.length + 1)).any fun i => sub.toList.isPrefixOf (s.toList.drop i)

/-! ## DR-043 -/

/-- DR-043.c1: nothing is raised unless the person turned notifications on and the browser
granted them. -/
@[dr_claim "DR-043.c1"]
theorem raised_only_when_on_and_granted (sup w : Bool) (p : Permission) (h fh a f : Bool) :
    raises sup w p h fh a f = true → w = true ∧ p = .granted := by
  cases sup <;> cases w <;> cases p <;> simp [raises, notifyActive]

/-- DR-043.c2: raised for an approval waiting (urgent: it stays until dismissed), a run that
finished or did not finish, a run stopped by an error, and a held queue. -/
@[dr_claim "DR-043.c2"]
theorem raised_for :
    notifyFrames.lookup "approval" = some (true, true) ∧
    "turn" ∈ notifyFrames.map (·.1) ∧ "failed" ∈ notifyFrames.map (·.1) ∧
    "queue" ∈ notifyFrames.map (·.1) := by decide

/-- DR-043.c3: raised only when it is news (the page hidden, or another session's event), and
for an approval also when the window is visible but unfocused: `always` is set for the
approval and, since DR-045, the plan waiting for review, and for nothing else. -/
@[dr_claim "DR-043.c3"]
theorem raised_only_when_news (sup w : Bool) (p : Permission) (h fh a f : Bool) :
    (raises sup w p h fh a f = true → h = true ∨ fh = false ∨ (a = true ∧ f = false)) ∧
    (notifyFrames.filter (·.2.2)).map (·.1) = ["approval", "plan_review"] := by
  refine ⟨?_, by decide⟩
  cases h <;> cases fh <;> cases a <;> cases f <;> simp [raises, elsewhere]

/-- DR-043.c4 as written: the tab title counts pending approvals plus held queues. -/
def countAsWritten : Prop := ∀ a h p, waitingCount a h p = a + h

/-- DR-043.c4 as amended by DR-045 ("it appears under 'Needs you' …, raises a notification and
counts in the tab title"): approvals, held queues and plans waiting; "(2) AutoSE" when two wait;
the count does not depend on whether notifications are on. -/
@[dr_claim "DR-043.c4"]
theorem title_counts_what_waits :
    (∀ a h p, waitingCount a h p = a + h + p) ∧ titleFor (waitingCount 1 1 0) = "(2) AutoSE" ∧
    titleFor (waitingCount 0 0 0) = "AutoSE" :=
  ⟨fun _ _ _ => rfl, by decide, by decide⟩

/-- The count as written and DR-045's cannot both hold: a waiting plan is counted. -/
theorem count_amended_by_DR_045 : ¬ countAsWritten := by
  intro h; have := h 0 0 1; simp [waitingCount] at this

/-- DR-043.c5: the server gains nothing: no API route about notifications or push, and the
notification script makes no network call. -/
@[dr_claim "DR-043.c5"]
theorem server_gains_nothing :
    (apiRoutes.all fun r => !hasInfix "notif" r && !hasInfix "push" r) = true ∧
    notifyNetworkCalls = [] :=
  ⟨by decide +kernel, rfl⟩

end AutoSE.Dashboard.Notify
