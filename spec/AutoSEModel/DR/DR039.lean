/-
DR-039: A Tool Call the Runtime Cannot Parse Is Retried, Not Fatal.

DR-039.c10 is refuted (#208): stated below as `c10`, its negation proved from the witness, and
the headline proved without it as `holds_except`. Several of this DR's rules are terminal
rendering, out of scope until the terminal screen model exists (see the list below).

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-039.toml`, with their reasons:
* DR-039.c5: Dashboard activity rendering.
* DR-039.c6: Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py and tests/model/test_findings_agentloop.py.
* DR-039.c7: Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py.
* DR-039.c8: Terminal rendering (src/tui/activity.py); tested in tests/test_tui.py.
* DR-039.c9: Terminal rendering (src/tui/activity.py) of the event's reason field; tested in tests/test_tui.py, tests/test_base_agent.py and tests/test_inference.py.
* DR-039.c11: Terminal rendering (src/tui/render.py outcome_panel, src/tui/app.py); tested in tests/test_tui.py.
* DR-039.c13: Terminal rendering (src/tui/app.py _render_answer); tested in tests/test_tui.py.
-/
import AutoSEModel.AgentLoop.Clip
import AutoSEModel.AgentLoop.Loop
import AutoSEModel.AgentLoop.Malformed
import AutoSEModel.AgentLoop.Prompts

namespace AutoSE.DR.DR_039

/-- "The Ollama client recognises its parser's errors (text naming an XML syntax error or a tool call) and raises `MalformedToolCallError`, a subclass of `InferenceError`, distinct from a connection failure or a context-length rejection." (DR-039.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.parse_error_recognised

/-- "`BaseAgent` catches it around the model call. It adds a user message saying what the runtime could not parse and asking for the call again, emits `tool_call_malformed` (stage, round, attempt, the error)" (DR-039.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.malformed_retried

/-- "At most three retries per stage call (`_MAX_MALFORMED_TOOL_CALLS`). A fourth malformed call re-raises" (DR-039.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.malformed_bounded

/-- "An unreachable server or a rejected key fails identically on every retry; retrying it only delays the report" (DR-039.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.other_error_not_retried

/-- "For that, `tool_call_malformed` also carries `reason`: the error's words for the person, empty when it has none." (DR-039.c12) -/
def c12 : Prop := type_of% @AutoSE.AgentLoop.Malformed.malformed_event_carries_reason

/-- "and runs the next round in the same call — keeping everything the stage has gathered" (DR-039.c14) -/
def c14 : Prop := type_of% @AutoSE.AgentLoop.malformed_round_not_counted

/-- "Otherwise it is the runtime's own error, cut at a word to fit the line, or inside a word
longer than half the line." (DR-039.c10): on every terminal, the reason row of a runtime's error
fits its line. -/
def c10 : Prop :=
  ∀ (width : Nat) (message : List Char),
    AgentLoop.Clip.richCells (AgentLoop.Clip.reasonRow AgentLoop.Clip.richCells width
      (AgentLoop.Clip.pickWhy [] message)) ≤ width

/-- c10 fails on a terminal 7 cells wide (#208). -/
theorem c10_refuted : ¬ c10 := by
  intro h
  have h1 := h 7 "unexpected token in the reply".toList
  have h2 := AgentLoop.Clip.reason_row_overflows_narrow_terminal.2
  exact absurd h1 (Nat.not_le.mpr h2)

/-- DR-039 decides: a tool call the runtime cannot parse is recognised as its own error and
retried in the same stage call, keeping what the stage gathered and not counting the round, with a
message to the model and a `tool_call_malformed` event carrying the reason for the person (the
runtime's own words, cut at a word to fit the line), up to three times; any other inference error,
such as an unreachable server or a rejected key, is not retried. -/
def spec : Prop := (c1 ∧ c2 ∧ c3 ∧ c14) ∧ c4 ∧ (c12 ∧ c10)

/-- `spec` without c10. -/
def specExcept : Prop := (c1 ∧ c2 ∧ c3 ∧ c14) ∧ c4 ∧ c12

/-- The headline cannot hold: c10 is refuted. -/
theorem not_spec : ¬ spec := fun h => c10_refuted h.2.2.2

/-- **DR-039**, the headline except the refuted rule c10 (#208). -/
@[dr_claim "DR-039"]
theorem holds_except : specExcept :=
  ⟨⟨@AutoSE.AgentLoop.parse_error_recognised, @AutoSE.AgentLoop.malformed_retried, @AutoSE.AgentLoop.malformed_bounded, @AutoSE.AgentLoop.malformed_round_not_counted⟩, @AutoSE.AgentLoop.other_error_not_retried, @AutoSE.AgentLoop.Malformed.malformed_event_carries_reason⟩

end AutoSE.DR.DR_039

