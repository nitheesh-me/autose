/-
DR-060: A Command Menu in the Dashboard.

Every rule of the decision as a named `Prop` (the statement of the theorem that proves it, over
`AutoSEModel.Dashboard.Palette`, palette.js's logic checked in node), each quoting the sentence
it states, and the headline `spec`. Not modelled as rules: the shortcut, the headings and the
matching, which decide nothing about what runs.

-/
import AutoSEModel.Dashboard.Palette

namespace AutoSE.DR.DR_060

/-- "**It has no behaviour of its own.** Each command calls what the page's own control calls (`decide`, `openDiff`, `setYolo`, …) or presses the control." (DR-060.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Palette.no_behaviour_of_its_own

/-- ""Run it" and "Always allow" are offered only for a one-line call of at most 160 characters, shown whole on a row that wraps and keeps its spaces." (DR-060.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Palette.answers_only_what_is_shown_whole

/-- ""Don't run" is always offered. A plan is approved from the menu only when it is the one on screen (DR-045)." (DR-060.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Palette.deny_always_plan_on_screen

/-- "Before anything is typed, the row Enter runs is never one that answers a call, approves a plan, resumes a held queue or stops a run" (DR-060.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Palette.enter_by_reflex_answers_nothing

/-- "The five commands used last come first next time, kept in this browser's `localStorage`. One-off answers are never remembered." (DR-060.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Palette.five_recent

/-- "what it refuses during a run is shown as unavailable with the reason." (DR-060.c6) -/
def c6 : Prop := type_of% @AutoSE.Dashboard.Palette.refused_shown_unavailable

/-- DR-060 decides: the command menu only calls what the page's controls call; it answers a
waiting call only when the call is shown whole, always offers "Don't run", approves only the
plan on screen, never answers by a reflex Enter, remembers five commands but no answers, and
shows what a run refuses as unavailable with the reason. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6

/-- **DR-060**, the headline. -/
@[dr_claim "DR-060"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Palette.no_behaviour_of_its_own, @AutoSE.Dashboard.Palette.answers_only_what_is_shown_whole, @AutoSE.Dashboard.Palette.deny_always_plan_on_screen, @AutoSE.Dashboard.Palette.enter_by_reflex_answers_nothing, @AutoSE.Dashboard.Palette.five_recent, @AutoSE.Dashboard.Palette.refused_shown_unavailable⟩

end AutoSE.DR.DR_060

