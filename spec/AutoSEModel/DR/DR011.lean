/-
DR-011: Preserve Oversized Tool Output as Recoverable Artifacts.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-011.toml`, with their reasons:
* DR-011.c4: OS file-permission behaviour; depends on the host filesystem.
-/
import AutoSEModel.Tools.Output

namespace AutoSE.DR.DR_011

/-- "Save the complete result to a content-addressed file under a workspace-local, git-ignored tool-output directory (derived from the tool name, arguments, and result, so identical calls deduplicate)." (DR-011.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Output.content_addressed

/-- "Return a bounded preview to the model containing both the beginning and the end of the result, with an explicit notice and the artifact's workspace-relative path" (DR-011.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Output.preview_has_both_ends

/-- "Retain a bounded number of the most recent such artifacts, removing the oldest on a best-effort basis." (DR-011.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Output.rotation_bounded

/-- "Never fail the underlying tool call if artifact persistence itself fails — fall back to the bounded head/tail preview with a notice that the full output could not be saved." (DR-011.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Output.save_failure_still_previews

/-- "The configured limit is at least 300 characters: a smaller `tuning.tool_output.max_chars` is raised to 300, as `count_limit` raises other counts below 1 to 1." (DR-011.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Output.limit_at_least_floor

/-- DR-011 decides: Preserve Oversized Tool Output as Recoverable Artifacts. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c5 ∧ c6

/-- **DR-011**, the headline. -/
@[dr_claim "DR-011"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.Output.content_addressed, @AutoSE.Tools.Output.preview_has_both_ends, @AutoSE.Tools.Output.rotation_bounded, @AutoSE.Tools.Output.save_failure_still_previews, @AutoSE.Tools.Output.limit_at_least_floor⟩

end AutoSE.DR.DR_011

