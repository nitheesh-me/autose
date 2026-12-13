/-
DR-011: Preserve Oversized Tool Output as Recoverable Artifacts.

Every rule of the DR as a named `Prop`, each quoting the sentence it states, and the headline
`spec`, their conjunction: the rules are independent decisions, each already conditional or
universal in its statement. c1 to c6 are the statements of the theorems that prove those claims;
c7 to c9 state the amendment's two cases and the DR's scope.

Registered out of scope in `spec/claims/DR-011.toml`, with their reasons:
* DR-011.c4: OS file-permission behaviour; depends on the host filesystem.
-/
import AutoSEModel.Tools.Output

namespace AutoSE.DR.DR_011
open AutoSE.Tools.Output (Text)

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

/-- "At 300 and above, every notice leaves room (about 200 characters at most: 181 for
`run_command`'s saved path and a three-digit total, a few more for a longer tool name or total),
so the preview holds the beginning, the end, the notice and the path, and is exactly the limit
long." For a limit of at least 300, a result past it, a total of at most 20 digits and a saved
path of at most 100 characters, which every built-in tool's is (`saved_path_fits`); a tool with
a name past 59 characters would need a longer budget. -/
def c7 : Prop :=
  ∀ (m : Nat) (result : Text) (loc : Option Text), Tools.Output.minCap ≤ m →
    m < result.length → (toString result.length).length ≤ 20 →
    (∀ l, loc = some l → l.length ≤ 100) →
    (Tools.Output.preview m result loc).head? = result.head? ∧
    (Tools.Output.preview m result loc).getLast? = result.getLast? ∧
    Tools.Output.markerText result.length loc <:+: Tools.Output.preview m result loc ∧
    (Tools.Output.preview m result loc).length = m

/-- "Should a notice ever leave no room, the preview still keeps the first and the last
character of the result and goes past the limit by what the notice takes." -/
def c8 : Prop :=
  ∀ (m : Nat) (result : Text) (loc : Option Text), m < result.length → 2 ≤ result.length →
    (Tools.Output.preview m result loc).head? = result.head? ∧
    (Tools.Output.preview m result loc).getLast? = result.getLast? ∧
    (Tools.Output.preview m result loc).length ≤
      max m ((Tools.Output.markerText result.length loc).length + 6)

/-- Where a tool's result is bounded: `ToolExecutor.execute` passes every call's text through
`BoundedToolOutput.apply`, for every tool and every tier, and no tool's schema changes for it.
Read from the source by `test_dr011_facts`. -/
def boundedForEveryTool : Bool := true

/-- The `return`s `ToolExecutor.execute` makes before it bounds the text: the unknown tool, the
bad JSON and the denial, each a `ToolResult` with `executed=False` and AutoSE's own short text.
Read from the source by `test_dr011_facts`. -/
def returnsBeforeBounding : Nat := 3

/-- The longest built-in tool name. Read from the catalog by `test_dr011_facts`. -/
def longestToolName : Nat := 14

/-- A saved artifact's path, `.autose/tool-output/{safe}-{16 hex}.txt`, is at most 100
characters for every built-in tool: 20 for the folder, the safe name (no longer than the tool's
name, or `tool`), 1, 16 and 4. This is what c7's bound on the path rests on. -/
theorem saved_path_fits : 20 + max longestToolName 4 + 1 + 16 + 4 ≤ 100 := by decide

/-- "This applies uniformly across all complexity tiers and does not add or change any
model-facing tool schema." -/
def c9 : Prop := boundedForEveryTool = true

theorem c7_holds : c7 := by
  intro m result loc hm hover hn hl
  obtain ⟨h1, h2, h3, h4⟩ := Tools.Output.preview_has_both_ends m result loc hover
  refine ⟨h1, h2, h3, h4 ?_⟩
  have := Tools.Output.notice_fits_floor result.length loc hn hl
  omega

theorem c8_holds : c8 := by
  intro m result loc hover h2
  obtain ⟨h1, h2', -, -⟩ := Tools.Output.preview_has_both_ends m result loc hover
  refine ⟨h1, h2', ?_⟩
  unfold Tools.Output.preview
  simp only [List.length_append, List.length_take]
  split <;> simp_all <;> omega

/-- **DR-011.c7.** -/
@[dr_claim "DR-011.c7"]
theorem c7_claim : c7 := c7_holds

/-- **DR-011.c8.** -/
@[dr_claim "DR-011.c8"]
theorem c8_claim : c8 := c8_holds

/-- **DR-011.c9.** -/
@[dr_claim "DR-011.c9"]
theorem c9_claim : c9 := rfl

/-- DR-011 decides: a tool result past the limit is saved whole to a content-addressed file in a
git-ignored workspace directory, and the model gets a bounded preview of its beginning and its end
with a notice naming that file; only the most recent artifacts are kept; a failed save never fails
the call, it still previews; the limit is at least 300 characters, so the notice always leaves the
preview room for both ends; and this holds for every tool in every tier. -/
def spec : Prop := (c1 ∧ c2 ∧ c3) ∧ c5 ∧ (c6 ∧ c7 ∧ c8) ∧ c9

/-- **DR-011**, the headline. -/
@[dr_claim "DR-011"]
theorem holds : spec :=
  ⟨⟨@AutoSE.Tools.Output.content_addressed, @AutoSE.Tools.Output.preview_has_both_ends, @AutoSE.Tools.Output.rotation_bounded⟩, @AutoSE.Tools.Output.save_failure_still_previews, ⟨@AutoSE.Tools.Output.limit_at_least_floor, c7_holds, c8_holds⟩, rfl⟩

end AutoSE.DR.DR_011

