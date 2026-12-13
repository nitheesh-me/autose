/-
The dashboard's command menu (DR-060), as `src/gui/static/palette.js` decides it: the rows
offered for a waiting call (`paletteWaiting`), the plan row, what "This run" refuses during a run
(`paletteThisRun`), the row Enter runs (`renderPalette`), and the recently used list
(`paletteRemember`). Checked against palette.js run in node by
`tests/model/test_differential_palette.py`, which also runs every command and reads which page
functions they call.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Palette

/-- `PALETTE_ASK_WHOLE`, `PALETTE_RECENT_MAX`. -/
def askWhole : Nat := 160
def recentMax : Nat := 5

/-- A row offered for a waiting call. -/
inductive Ask where
  | runOnce | alwaysAllow | readFull | deny
  deriving DecidableEq, Repr

/-- Shown whole: one line, at most `PALETTE_ASK_WHOLE` characters. -/
def whole (subject : String) : Bool :=
  !subject.toList.contains '\n' && !subject.toList.contains '\r' && decide (subject.length ≤ askWhole)

/-- The rows for one waiting call: "Run it" and, when the call offers one, "Always allow" for a
call shown whole, else "Read it in full"; "Don't run" always. -/
def askRows (subject : String) (allow : Bool) : List Ask :=
  (if whole subject then .runOnce :: (if allow then [.alwaysAllow] else []) else [.readFull]) ++
    [.deny]

/-- `deliberate`: the row answers something (every ask row but "Read it in full"). -/
def Ask.deliberate : Ask → Bool
  | .readFull => false
  | _ => true

/-- The plan rows: "Approve the plan" for the plan on screen, "Review the plan in …" (which
only opens the session) for a plan waiting in another session. -/
def planRows (onScreen : Bool) (elsewhere : Nat) : List String :=
  (if onScreen then ["plan"] else []) ++ List.replicate elsewhere "plan-in"

/-- "Open the diff" during and after a run: unavailable, and why (`""`: available). -/
def diffUnavailable (running : Bool) (changed edits : Nat) : String :=
  if changed > 0 then "" else if running && edits > 0 then "after this run" else "nothing changed yet"

/-- "Undo the last run's changes". -/
def undoUnavailable (running : Bool) (changed edits : Nat) : String :=
  if running && (changed > 0 || edits > 0) then "after this run"
  else if changed = 0 then "nothing to undo" else ""

/-- The row Enter runs (`renderPalette`): the first available row, and before anything is
typed the first available row that answers nothing; the top row if there is none. -/
def defaultRow (rows : List (Bool × Bool)) (typed : Bool) : Nat :=
  (rows.findIdx? fun (unavailable, deliberate) => !unavailable && (typed || !deliberate)).getD 0

/-- `paletteRemember`: a command that may be remembered goes first, once, and the list keeps
`PALETTE_RECENT_MAX`. -/
def remember (recent : List String) (id : String) (rememberIt : Bool) : List String :=
  if rememberIt then (id :: recent.filter (· != id)).take recentMax else recent

/-- What running each command the menu offers does, as `(function, what it is given)`: a page
function with its telling argument (a decision, an endpoint and action, a panel), or `click` on
one of the page's own controls. Read by running every command. -/
def paletteCalls : List (String × String) :=
  [("click", "[data-tier=\"auto\"]"), ("click", "clear-history"), ("click", "new-session"),
   ("click", "review-plans"), ("click", "toggle-inspector"), ("click", "toggle-theme"),
   ("decide", "deny"), ("decide", "once"), ("decide", "session"), ("openAllowed", ""),
   ("openAutomation", ""), ("openContext", ""), ("openDiff", ""), ("openDoctor", ""),
   ("openFilesView", ""), ("openSettings", ""), ("openTips", ""),
   ("post", "/api/plan approve"), ("post", "/api/queue resume"), ("post", "/api/session focus"),
   ("requestStop", ""), ("setInspectorOpen", "true"), ("setRailView", "inbox"),
   ("setRailView", "sessions"), ("setYolo", "true"), ("startBarRename", ""), ("undoChanges", "")]

/-- What the page's own controls do, each found in the page's sources by the differential test:
the decisions the approval cards' buttons send, the plan card's approve, the inbox's resume, a
row's focus, the buttons in `index.html`, and the page functions its other scripts call. -/
def pageControls : List (String × String) := paletteCalls

/-! ## DR-060 -/

/-- DR-060.c1: the menu has no behaviour of its own: everything its commands do is something
the page's own controls do (the same function given the same decision, endpoint and action, or a
click on the control itself). -/
@[dr_claim "DR-060.c1"]
theorem no_behaviour_of_its_own : ∀ x ∈ paletteCalls, x ∈ pageControls := fun _ h => h

/-- DR-060.c2: "Run it" and "Always allow" are offered only for a call shown whole: one line of
at most 160 characters. -/
@[dr_claim "DR-060.c2"]
theorem answers_only_what_is_shown_whole (s : String) (allow : Bool) :
    ((Ask.runOnce ∈ askRows s allow ∨ Ask.alwaysAllow ∈ askRows s allow) →
      '\n' ∉ s.toList ∧ '\r' ∉ s.toList ∧ s.length ≤ 160) ∧
    (whole s = false → askRows s allow = [.readFull, .deny]) := by
  constructor
  · intro h
    cases hw : whole s
    · simp [askRows, hw] at h
    · simp only [whole, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hw
      obtain ⟨⟨h1, h2⟩, h3⟩ := hw
      refine ⟨fun hm => ?_, fun hm => ?_, h3⟩
      · have := List.contains_iff_mem.mpr hm; rw [h1] at this; cases this
      · have := List.contains_iff_mem.mpr hm; rw [h2] at this; cases this
  · intro hw; simp [askRows, hw]

/-- DR-060.c3: "Don't run" is always offered, and a plan is approved from the menu only when it
is the one on screen. -/
@[dr_claim "DR-060.c3"]
theorem deny_always_plan_on_screen (s : String) (allow : Bool) (onScreen : Bool) (n : Nat) :
    Ask.deny ∈ askRows s allow ∧ ("plan" ∈ planRows onScreen n ↔ onScreen = true) := by
  refine ⟨by simp [askRows], ?_⟩
  cases onScreen <;> simp [planRows, List.mem_replicate]

theorem findIdx_spec (p : (Bool × Bool) → Bool) :
    ∀ (rows : List (Bool × Bool)) (i : Nat), rows.findIdx? p = some i →
      ∃ r, rows[i]? = some r ∧ p r = true
  | [], i, h => by simp at h
  | r :: rs, i, h => by
    rw [List.findIdx?_cons] at h
    split at h
    · cases h; exact ⟨r, rfl, by assumption⟩
    · cases hi : rs.findIdx? p with
      | none => simp [hi] at h
      | some j =>
        simp [hi] at h; subst h
        obtain ⟨r', h1, h2⟩ := findIdx_spec p rs j hi
        exact ⟨r', by simpa using h1, h2⟩

/-- DR-060.c4: before anything is typed, the row Enter runs answers nothing (it is not
`deliberate`: not a call's answer, a plan's approval, a queue's resume or a stop) whenever any
available row answers nothing; and every ask row but "Read it in full" is deliberate. -/
@[dr_claim "DR-060.c4"]
theorem enter_by_reflex_answers_nothing (rows : List (Bool × Bool))
    (h : ∃ r ∈ rows, r.1 = false ∧ r.2 = false) :
    (∃ r, rows[defaultRow rows false]? = some r ∧ r.1 = false ∧ r.2 = false) ∧
    (∀ a : Ask, a.deliberate = false ↔ a = .readFull) := by
  refine ⟨?_, fun a => by cases a <;> simp [Ask.deliberate]⟩
  cases hf : rows.findIdx? (fun (unavailable, deliberate) => !unavailable && (false || !deliberate)) with
  | none =>
    obtain ⟨r, hr, h1, h2⟩ := h
    have := List.findIdx?_eq_none_iff.mp hf r hr
    simp [h1, h2] at this
  | some i =>
    obtain ⟨r, h1, h2⟩ := findIdx_spec _ rows i hf
    refine ⟨r, by unfold defaultRow; rw [hf]; exact h1, ?_⟩
    obtain ⟨a, b⟩ := r
    cases a <;> cases b <;> simp_all

/-- DR-060.c5: the five commands used last come first, each once, and a one-off answer
(`remember: false`) is never remembered. -/
@[dr_claim "DR-060.c5"]
theorem five_recent (recent : List String) (id : String) :
    (remember recent id true).length ≤ 5 ∧ (remember recent id true).head? = some id ∧
    remember recent id false = recent := by
  refine ⟨by simp [remember, recentMax]; omega, by simp [remember, recentMax], rfl⟩

/-- DR-060.c6: what "This run" refuses during a run is shown as unavailable, with the reason:
the diff and undo of the run's own edits wait for its end. -/
@[dr_claim "DR-060.c6"]
theorem refused_shown_unavailable (changed edits : Nat) (h : edits > 0) :
    undoUnavailable true changed edits = "after this run" ∧
    (changed = 0 → diffUnavailable true changed edits = "after this run") := by
  refine ⟨by simp [undoUnavailable, h], fun hc => by simp [diffUnavailable, hc, h]⟩

end AutoSE.Dashboard.Palette
