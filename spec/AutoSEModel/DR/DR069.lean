/-
DR-069: Execute Starts With the Files the Plan Names.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Pipeline.Inputs

namespace AutoSE.DR.DR_069

/-- "AutoSE finds every path-like token in the plan and the ledger, keeps those that are files inside the workspace, and adds each one as `read_file` would show it" (DR-069.c1) -/
def c1 : Prop := type_of% @AutoSE.Pipeline.Inputs.every_path_like_token_found

/-- "The files are read from disk each time Execute starts, including after a loopback, so it sees them as they are, not as Plan saw them." (DR-069.c2) -/
def c2 : Prop := type_of% @AutoSE.Pipeline.Inputs.section_reads_current_disk

/-- "At most four files and 12,000 characters are included. A file that would go over the limit is left out whole, and Execute reads it itself. When the plan names no file that exists, nothing is added." (DR-069.c3) -/
def c3 : Prop := type_of% @AutoSE.Pipeline.Inputs.named_section_bounded

/-- "DR-004's clean memory per stage is unchanged." (DR-069.c4) -/
def c4 : Prop := type_of% @AutoSE.Pipeline.Facts.execute_memory_clean

/-- `_HEADING`: the heading the named files go under. -/
@[py_mirror "logic.workflows.named_files._HEADING"]
def heading : String := "# Current contents of the files the plan names"

/-- "Execute's input includes the current contents of the files the plan names. … under the
heading \"Current contents of the files the plan names\"": the section's heading. That the section
is part of Execute's input is c4's `_stage_prompt` fact. -/
def c5 : Prop := heading = "# Current contents of the files the plan names"

/-- **DR-069.c5.** -/
@[dr_claim "DR-069.c5"]
theorem c5_claim : c5 := rfl

/-- DR-069 decides: Execute Starts With the Files the Plan Names. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5

/-- **DR-069**, the headline. -/
@[dr_claim "DR-069"]
theorem holds : spec :=
  ⟨@AutoSE.Pipeline.Inputs.every_path_like_token_found, @AutoSE.Pipeline.Inputs.section_reads_current_disk, @AutoSE.Pipeline.Inputs.named_section_bounded, @AutoSE.Pipeline.Facts.execute_memory_clean, rfl⟩

end AutoSE.DR.DR_069

