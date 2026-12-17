/-
DR-041: The Inspector's Usage Tab Shows Where the Tokens and the Time Went.

Every rule of the decision as a named `Prop` (the statement of the theorem that proves it, over
`AutoSEModel.Dashboard.Usage`, the page scripts' logic checked in node), each quoting the
sentence it states. Amended by DR-055, which keeps a turn's steps and rounds: "the per-round and
per-stage detail exists only for runs the page saw" (`Dashboard.Usage.detailOnlyForRunsSeenAsWritten`)
cannot hold beside it (`Dashboard.Usage.detail_amended_by_DR_055`), and c1 is proved as amended.

-/
import AutoSEModel.Dashboard.Usage

namespace AutoSE.DR.DR_041

/-- "A stored turn contributes its totals; the per-round and per-stage detail exists only for runs the page saw." (DR-041.c1) -/
def c1 : Prop := type_of% @AutoSE.Dashboard.Usage.stored_turns_contribute_totals

/-- "At the end of a turn the context meter keeps the last round's prompt size (or the budget's estimate where the runtime reports none); the turn's summed `prompt_tokens` is only a fallback when no round was seen." (DR-041.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Usage.meter_shows_last_round

/-- "Sizes go in SVG attributes, colours in classes, and a test fails if a page script writes an inline style." (DR-041.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Usage.no_inline_styles

/-- DR-041 decides: the Usage tab shows the session's totals, a bar per turn with a total, and a
run's per-stage table and per-round bars when its rounds are known; the context meter keeps the
last round's size at the end of a turn; and charts use no inline style. -/
def spec : Prop := c1 ∧ c2 ∧ c3

/-- **DR-041**, the headline. -/
@[dr_claim "DR-041"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Usage.stored_turns_contribute_totals, @AutoSE.Dashboard.Usage.meter_shows_last_round, @AutoSE.Dashboard.Usage.no_inline_styles⟩

end AutoSE.DR.DR_041

