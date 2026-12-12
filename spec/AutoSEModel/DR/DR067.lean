/-
DR-067: Stages Share One System Message; Each Stage's Rules Lead Its First User Message.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-067.toml`, with their reasons:
* DR-067.c5: Performance measurement on an external runtime.
-/
import AutoSEModel.AgentLoop.Prompts

namespace AutoSE.DR.DR_067

/-- "The system message is the shared opening only (`SHARED_PROMPT`), identical for every stage. Each stage's own rules are placed at the start of its first user message, ahead of the stage input (the request, the plan, the ledger)." (DR-067.c1) -/
def c1 : Prop := type_of% @AutoSE.AgentLoop.stages_share_system_message

/-- "The same applies to the one-off repair call (`repair_output`)." (DR-067.c2) -/
def c2 : Prop := type_of% @AutoSE.AgentLoop.repair_split_same_way

/-- "A prompt configured under DR-021 is split the same way when it begins with the shared opening. One that does not is sent whole as the system message, as before." (DR-067.c3) -/
def c3 : Prop := type_of% @AutoSE.AgentLoop.configured_prompt_split

/-- "No stage is told anything different, sees anything more, or gets a different tool." (DR-067.c4) -/
def c4 : Prop := type_of% @AutoSE.AgentLoop.split_loses_nothing

/-- DR-067 decides: every stage's system message is the shared opening alone, and the stage's own
rules lead its first user message, for the repair call and a configured prompt that begins with
the shared opening too; no stage is told, shown or given anything different. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4

/-- **DR-067**, the headline. -/
@[dr_claim "DR-067"]
theorem holds : spec :=
  ⟨@AutoSE.AgentLoop.stages_share_system_message, @AutoSE.AgentLoop.repair_split_same_way, @AutoSE.AgentLoop.configured_prompt_split, @AutoSE.AgentLoop.split_loses_nothing⟩

end AutoSE.DR.DR_067

