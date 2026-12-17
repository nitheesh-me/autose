/-
DR-072: One Short Validate Prompt, and the Output of Commands Run After the Last Edit.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.
DR-083 stopped running Validate in craft and forge; `compatible_with_DR_083` shows this DR's
rules, which describe Validate's input, hold beside it.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Inputs
import AutoSEModel.DR.DR072Py

namespace AutoSE.DR.DR_072

/-- "The separate short prompt DR-071 added for small changes is no longer needed and is removed, so every change gets the same instructions. A configured `validate` prompt (DR-021) still replaces it." (DR-072.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Facts.one_validate_prompt

/-- "The execute stage's `run_command` is wrapped like its write tools (DR-008's `instrument`). A result that ends in its exit code is kept with its command. A refusal, a timeout or a command left running in the background has no final output and is not kept." (DR-072.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Inputs.kept_iff_finished

/-- "Any accepted write clears what was kept, because a command run before it describes code that has changed." (DR-072.c3) -/
def c3 : Prop := type_of% @AutoSE.Pipeline.Inputs.accepted_write_clears

/-- "At most the last 3 commands are kept, with the last 2,000 characters of each" (DR-072.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Inputs.kept_bounded

/-- "**Validate gets them under "Commands run after the last edit".**" (DR-072.c5) -/
def c5 : Prop := type_of% @AutoSE.Pipeline.Facts.commands_to_validate

/-- "The ledger rule now allows `Verified` from "the diff or command output AutoSE put in your input"." (DR-072.c6) -/
def c6 : Prop := type_of% @AutoSE.Pipeline.Facts.verified_from_input

/-- "A shell command can change files without a write tool, and such a change does not clear the kept output." (DR-072.c7) -/
def c7 : Prop := type_of% @AutoSE.Pipeline.Inputs.command_does_not_clear

/-- DR-072 decides: every change gets the one Validate prompt, and Validate is given the output of
the last few commands run after the last edit, cut to their ends; any accepted write clears it,
a shell command that changes files does not, and a requirement may be verified from that output. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7

/-- **DR-072**, the headline. -/
@[dr_claim "DR-072"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Facts.one_validate_prompt, @AutoSE.Pipeline.Inputs.kept_iff_finished, @AutoSE.Pipeline.Inputs.accepted_write_clears, @AutoSE.Pipeline.Inputs.kept_bounded, @AutoSE.Pipeline.Facts.commands_to_validate, @AutoSE.Pipeline.Facts.verified_from_input, @AutoSE.Pipeline.Inputs.command_does_not_clear⟩

/-- DR-072 and DR-083 hold together: no tier runs Validate now, so what DR-072 decides about
Validate's input is dormant, and it still holds of the code that builds that input, which DR-083
leaves in place. -/
theorem compatible_with_DR_083 :
    spec ∧ Pipeline.Facts.craftStages = ["plan", "execute"] ∧
      Pipeline.Facts.forgeStages = ["design", "plan", "execute"] :=
  ⟨holds, Pipeline.Facts.no_validate_stage.1, Pipeline.Facts.no_validate_stage.2.1⟩

end AutoSE.DR.DR_072

