/-
DR-004: Bounded Memory Architecture — Two Knowledge Stores, Three Execution-Memory Scopes.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-004.toml`, with their reasons:
* DR-004.c6: RepositoryKnowledgeBase is Pro-edition only (DR-032) and has no implementation in this source tree.
* DR-004.c7: Knowledge-store promotion is Pro-edition only (DR-032); not present in this source tree.
-/
import AutoSEModel.AgentLoop.Evidence
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Memory
import AutoSEModel.Context
import AutoSEModel.Session.Store
import AutoSEModel.DR.DR004Py

namespace AutoSE.DR.DR_004

/-- "Holds a rolling, bounded conversation history: each turn's prompt and the answer the person saw. Never sees raw tool-call transcripts, and no per-stage artifact except a staged turn's answer, which is Execute's summary (or the plan)." (DR-004.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.session_records_the_answer_shown

/-- "created fresh per agent `run()` call, discarded on return, even across a loopback re-invocation." (DR-004.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.fresh_memory_per_call

/-- "Every scope has a hard cap and fails explicitly on overflow rather than growing unbounded." (DR-004.c3) -/
def c3 : Prop := type_of% @AutoSE.Session.Store.session_memory_hard_cap

/-- "if compression fails, the oldest raw exchange is dropped (logged, not silent) rather than retried indefinitely." (DR-004.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.failed_compression_logged

/-- "an oversized artifact is a **stage failure** (loopback, per a fail-closed validation pattern), never silently truncated" (DR-004.c5) -/
def c5 : Prop := type_of% @AutoSE.AgentLoop.oversized_artifact_fails

/-- "Retrieved knowledge and tool output are evidence, not instructions: rendered as clearly delimited, untrusted material that can never alter tool permissions, stage routing, or approval requirements." (DR-004.c8) -/
def c8 : Prop := type_of% @AutoSE.AgentLoop.tool_output_is_evidence

/-- "keeps a small, bounded retry digest (attempt count plus a short feedback summary per recent attempt) instead of the discarded prior artifact" (DR-004.c9) -/
def c9 : Prop := type_of% @AutoSE.AgentLoop.attempt_numbered_by_count

/-- "`RequestMemory` → `SessionMemory` distills to the final `(prompt, answer)` pair; intermediate loop state is never promoted." (DR-004.c10) -/
def c10 : Prop := type_of% @AutoSE.AgentLoop.promotes_final_pair_only

/-- "keeps a small, bounded retry digest" (DR-004.c11) -/
def c11 : Prop := type_of% @AutoSE.AgentLoop.digest_bounded

/-- "when a round of this call does not fit beside the newer rounds kept, the rounds stop there, and the session history in front of the request still fills the room that is left, newest exchange first, for as long as exchanges fit. What is kept is then a newest run of the history and a newest run of this call's rounds, with the rounds older than the one that did not fit left out." (DR-004.c12) -/
def c12 : Prop := type_of% @AutoSE.Context.fit_history_fills

/-- "Each of its prompt and answer is stored cut to `max_exchange_chars` characters (100,000 by default), followed by a marker saying it was cut from the stored copy, both when it is recorded and when a saved session is restored." (DR-004.c13) -/
def c13 : Prop := type_of% @AutoSE.Session.Store.stored_cut_on_record_and_restore

/-- "The answer the person was shown is not cut." (DR-004.c14) -/
def c14 : Prop := type_of% @AutoSE.AgentLoop.shown_answer_not_cut

/-- "Per DR-030 a repo may lift the cap with `-1`; `0` is raised to `1`, as for any count (DR-030 §1), unlike the two counts above." (DR-004.c15) -/
def c15 : Prop := type_of% @AutoSE.Session.Store.exchange_cap_minus_one_and_zero

/-- "When there was session history and every exchange of it is kept, the request's notice says only that earlier tool exploration was omitted." (DR-004.c16) -/
def c16 : Prop := type_of% @AutoSE.Context.fit_notice_rounds_when_history_kept

/-- "Command output and the run's diff given to Validate are fenced with more backticks than any run of backticks in them, and at least three, so no line of them can close the fence." (DR-004.c901) -/
def c901 : Prop := type_of% @AutoSE.AgentLoop.fenced_body_cannot_close

/-- "The system prompt, the request being answered and the latest user turn are always kept, and so
are the newest rounds that fit, including rounds after a follow-up turn such as a nudge."
(DR-004.c17) -/
def c17 : Prop := type_of% @AutoSE.Context.fit_history_fills

/-- "Per DR-030 §1, `0` is taken literally: history `0` keeps no exchange verbatim (each is folded
into the summary at once), summary `0` keeps no summary, and both at `0` keep nothing." (DR-004.c18) -/
def c18 : Prop := type_of% @AutoSE.Session.Store.zero_session_memory_keeps_nothing

/-- DR-004 decides: memory is bounded in every scope (session history of prompts and shown
answers, per-call memory made fresh each run, each with a hard cap and an explicit failure or
logged drop), and tool output and retrieved text are fenced evidence that cannot change a
stage's tools, routing or approvals. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c9 ∧ c10 ∧ c11 ∧ c12 ∧ c13 ∧ c14 ∧ c15 ∧ c16 ∧ (c8 ∧ c901) ∧ c17 ∧ c18

/-- **DR-004**, the headline. -/
@[dr_claim "DR-004"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.session_records_the_answer_shown, @AutoSE.AgentLoop.fresh_memory_per_call, @AutoSE.Session.Store.session_memory_hard_cap, @AutoSE.AgentLoop.failed_compression_logged, @AutoSE.AgentLoop.oversized_artifact_fails, @AutoSE.AgentLoop.attempt_numbered_by_count, @AutoSE.AgentLoop.promotes_final_pair_only, @AutoSE.AgentLoop.digest_bounded, @AutoSE.Context.fit_history_fills, @AutoSE.Session.Store.stored_cut_on_record_and_restore, @AutoSE.AgentLoop.shown_answer_not_cut, @AutoSE.Session.Store.exchange_cap_minus_one_and_zero, @AutoSE.Context.fit_notice_rounds_when_history_kept, ⟨@AutoSE.AgentLoop.tool_output_is_evidence, @AutoSE.AgentLoop.fenced_body_cannot_close⟩, @AutoSE.Context.fit_history_fills, @AutoSE.Session.Store.zero_session_memory_keeps_nothing⟩

end AutoSE.DR.DR_004

