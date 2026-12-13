/-
DR-063: Suggested Follow-ups Are Worked Out From the Run, Not Generated.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-063.toml`, with their reasons:
* DR-063.c9: Browser chip behaviour in app.js.
-/
import AutoSEModel.Session.FollowUps
import AutoSEModel.Web.Labels

namespace AutoSE.DR.DR_063

/-- "`suggest_follow_ups(turn)` in logic is a pure function of a finished turn. It reads only fields the stored record also has (`prompt`, `answer`, `stop_reason`, `requirements`, `route`, `changes`, `undone`), so a turn reloaded from disk gets the suggestions it had live. No model is called." (DR-063.c1) -/
def c1 : Prop := type_of% @AutoSE.Session.FollowUps.reads_only_stored_fields

/-- "A run stopped by the person or by a limit (`cancelled`, `round_cap`, `attempts_exhausted`, `time_budget_exhausted`): "Carry on from where it stopped". Any other failure: "Try again: <what failed>", in plain words." (DR-063.c2) -/
def c2 : Prop := type_of% @AutoSE.Session.FollowUps.stop_or_try_again_first

/-- "Requirements the validator marked Failed, and, in a run that completed, requirements it never verified (DR-038): "Finish R3: <requirement>", at most two of them. When no check ran (DR-083), a completed run suggests only requirements Execute left unfinished; one left `Implemented` counts as finished. In a run that stopped, an unverified requirement is left to "carry on"." (DR-063.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.FollowUps.unchecked_run_suggests_unfinished

/-- "Files still changed (DR-024; undone ones do not count): "Add tests for <file>" when the run completed, changed a source file and touched no test file; "Run the tests" when it completed and changed code or tests; "Explain what you changed in <file>" whatever the ending." (DR-063.c4) -/
def c4 : Prop := type_of% @AutoSE.Session.FollowUps.explain_whatever_the_ending

/-- "Nothing at all is better than a vague suggestion." (DR-063.c5) -/
def c5 : Prop := type_of% @AutoSE.Session.FollowUps.nothing_rather_than_vague

/-- "Never more than three, no repeats, no empty label or request, and no decision-record number on a label. The request is never rewritten" (DR-063.c6) -/
def c6 : Prop := type_of% @AutoSE.Web.Labels.follow_ups_bounded_clean

/-- ""carry on" must restate what to carry on with, once, however many times the run has been carried on." (DR-063.c7) -/
def c7 : Prop := type_of% @AutoSE.Session.FollowUps.carry_on_restates_once

/-- "The turn payload sends them as `follow_ups: [{label, prompt}]`, worked out each time and never stored." (DR-063.c8) -/
def c8 : Prop := type_of% @AutoSE.Session.FollowUps.follow_ups_never_stored

/-- "After a run that ended with no turn, `/next` offers nothing." (DR-063.c10) -/
def c10 : Prop := type_of% @AutoSE.Session.FollowUps.next_after_no_turn_offers_nothing

/-- "Never more than three, no repeats, no empty label or request" (DR-063.c11) -/
def c11 : Prop := type_of% @AutoSE.Session.FollowUps.at_most_three_distinct_nonempty

/-- "The request is never rewritten" (DR-063.c12) -/
def c12 : Prop := type_of% @AutoSE.Session.FollowUps.request_never_rewritten

/-- DR-063 decides: follow-up suggestions are a pure function of a finished turn, reading only
what its stored record holds: carry on (restating the request once) after a stop or a limit, try
again after another failure, finish a requirement left unmet (at most two), add tests or run them
for changed files; never more than three, no repeats, nothing empty, no decision-record number,
the request never rewritten, and nothing rather than something vague; they are worked out for each
payload and never stored, and `/next` offers nothing after a run that left no turn. -/
def spec : Prop := c1 ∧ (c2 ∧ c7 ∧ c3 ∧ c4) ∧ (c5 ∧ c6 ∧ c11 ∧ c12) ∧ (c8 ∧ c10)

/-- **DR-063**, the headline. -/
@[dr_claim "DR-063"]
theorem holds : spec :=
  ⟨@AutoSE.Session.FollowUps.reads_only_stored_fields, ⟨@AutoSE.Session.FollowUps.stop_or_try_again_first, @AutoSE.Session.FollowUps.carry_on_restates_once, @AutoSE.Session.FollowUps.unchecked_run_suggests_unfinished, @AutoSE.Session.FollowUps.explain_whatever_the_ending⟩, ⟨@AutoSE.Session.FollowUps.nothing_rather_than_vague, @AutoSE.Web.Labels.follow_ups_bounded_clean, @AutoSE.Session.FollowUps.at_most_three_distinct_nonempty, @AutoSE.Session.FollowUps.request_never_rewritten⟩, ⟨@AutoSE.Session.FollowUps.follow_ups_never_stored, @AutoSE.Session.FollowUps.next_after_no_turn_offers_nothing⟩⟩

end AutoSE.DR.DR_063

