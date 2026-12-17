/-
DR-074: File Names Match Ignoring Case, on Every Platform.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

-/
import AutoSEModel.Tools.Names

namespace AutoSE.DR.DR_074

/-- "A new private helper, `_matches_name`, is used by `find_files`' `name_pattern` and by `_search_candidates`, which applies `search_files`' `file_pattern`." (DR-074.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Names.helper_used_by_both

/-- "`list_files`' `pattern` is not covered" (DR-074.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Names.list_files_not_covered

/-- "**One helper, both call sites, case folded on both sides on every platform.**" (DR-074.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Names.folded_both_sides

/-- "**The exact match is kept as well, so folding only ever adds matches.**" (DR-074.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Names.exact_kept

/-- "Folding explicitly and then calling `fnmatchcase` makes the behaviour the same on Windows, macOS and Linux rather than an accident of which `os.path` is loaded." (DR-074.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Names.platform_independent

/-- "`_SKIP_DIRECTORIES` and `_is_skipped`, the `sorted(...)` result order, the `"No files matching '<pattern>' under <directory>"` and `"No matches for '<text>' in <directory>"` texts, and the `path:line: text` result format are all as they were." (DR-074.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Names.unchanged_shapes

/-- "`_PATH_ARGUMENT_NAMES` in `src/logic/common/agent.py` deliberately excludes `name_pattern` and `file_pattern` from its normalisation, so `find_files("PROBLEMS.md")` after `find_files("problems.md")` is a new call." (DR-074.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Names.pattern_case_is_a_new_call

/-- DR-074 decides: `find_files` and `search_files` match file names through one helper that
folds case on both sides on every platform and keeps the exact match, so folding only adds
matches; `list_files` and everything else about those tools is unchanged. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7

/-- **DR-074**, the headline. -/
@[dr_claim "DR-074"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.Names.helper_used_by_both, @AutoSE.Tools.Names.list_files_not_covered, @AutoSE.Tools.Names.folded_both_sides, @AutoSE.Tools.Names.exact_kept, @AutoSE.Tools.Names.platform_independent, @AutoSE.Tools.Names.unchanged_shapes, @AutoSE.Tools.Names.pattern_case_is_a_new_call⟩

end AutoSE.DR.DR_074

