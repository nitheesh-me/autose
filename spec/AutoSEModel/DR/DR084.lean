/-
DR-084: Five Fixes for Small Local Models, Carried Over from the Pro Edition.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-084.toml`, with their reasons:
* DR-084.c9: A disclaimer about what the check is, not a property of the code.
* DR-084.c11: A measurement on the Pro edition's runs, not a property of the code.
* DR-084.c12: A measurement on the Pro edition's runs, not a property of the code.
* DR-084.c914: A text heuristic in Python (`_refuse_handed_strings`); the shell model takes words from an oracle and does not read program text. Tested by tests/model/test_shell_check_reads.py.

Amended by #70: a word starting with `~` is refused wherever it would land (c6). Item 4 as written
before it is `homeWordJudgedByLanding`; `home_word_rule_superseded` proves the conflict.
-/
import AutoSEModel.Providers.StreamCheck
import AutoSEModel.SmallModels.Claims
import AutoSEModel.SmallModels.GluedOptions
import AutoSEModel.SmallModels.ShellReads

namespace AutoSE.DR.DR_084

/-- "When no file or folder of that name exists and the path with `/` in front lies inside the workspace, that is the path used." (DR-084.c1) -/
def c1 : Prop := type_of% @AutoSE.SmallModels.rooted_path_used_when_inside

/-- "A streamed reply that keeps repeating itself is stopped." (DR-084.c2) -/
def c2 : Prop := type_of% @AutoSE.SmallModels.every_stream_checks_repetition

/-- "Once the latest 1,500 characters of text and tool arguments compress below 12% of their size, the stream raises a malformed-call error" (DR-084.c3) -/
def c3 : Prop := type_of% @AutoSE.SmallModels.repeating_window_stops

/-- "Digits in error results are replaced before the no-progress digest, as elapsed times already were." (DR-084.c4) -/
def c4 : Prop := type_of% @AutoSE.SmallModels.error_digits_replaced

/-- "An error that differs only in a number is not progress." (DR-084.c5) -/
def c5 : Prop := type_of% @AutoSE.SmallModels.number_only_error_not_progress

/-- "It now reads shell words (here-document bodies excluded), resolves those that start with `/` or `..`, or follow `cd`, and refuses what lands outside the workspace; a word that starts with `~` is refused without being resolved, wherever it would land." (DR-084.c6) -/
def c6 : Prop := type_of% @AutoSE.SmallModels.home_path_always_refused

/-- "it still refuses paths outside the workspace, but like before, a subshell or an expanded variable reaches the shell unexamined, and so do a file a command writes and a program other than a shell then reads or runs, and a place a program works out for itself" (DR-084.c7) -/
def c7 : Prop := type_of% @AutoSE.SmallModels.ShellReads.outside_paths_refused

/-- "Execute can check its work with ordinary commands (`cd`, inline Python, here-documents) without being refused." (DR-084.c8) -/
def c8 : Prop := type_of% @AutoSE.SmallModels.ordinary_checks_allowed

/-- "It now uses `stdin=DEVNULL` and `errors="replace"`, as background processes already did." (DR-084.c10) -/
def c10 : Prop := type_of% @AutoSE.SmallModels.command_reads_no_terminal

/-- "Ollama's own reader now runs the same check." (DR-084.c13) -/
def c13 : Prop := type_of% @AutoSE.SmallModels.ollama_runs_the_same_check

/-- "A tool call Ollama sends whole is counted by its arguments' JSON text." (DR-084.c14) -/
def c14 : Prop := type_of% @AutoSE.SmallModels.ollama_tool_arguments_counted_as_json

/-- "Both readers now share one check (`_RepetitionCheck` and `_stop_if_repeating` in `openai_compatible.py`)." (DR-084.c15) -/
def c15 : Prop := type_of% @AutoSE.SmallModels.readers_share_one_check

/-- "A path inside a quoted argument, or in a here-document that a program other than a shell reads, is checked too, piece by piece, as a word is: `python3 -c "print(open('/etc/hostname').read())"` is refused again, as it was before this decision; a piece of slashes only (`10 / 2`) and a `~` that is neither a quoted `'~'` nor the start of `~/` are not paths." (DR-084.c911) -/
def c911 : Prop := type_of% @AutoSE.SmallModels.ShellReads.inner_pieces_checked

/-- "A here-document is found by following the shell's quotes, comments and here-strings (`<<<`), and a delimiter the check does not take apart exactly as every shell would (one with a backslash, `$` or a backtick) sets nothing aside; a body is read as commands when a shell in the same command can run it (`sh <<EOF`, `cat <<EOF | sh`), and not at all when `cat` or `tee` only writes it to a file." (DR-084.c912) -/
def c912 : Prop := type_of% @AutoSE.SmallModels.ShellReads.heredocs_found_by_following_quotes

/-- "A shell's `-c` script and what `eval` runs are read as commands, and so is any word that holds a command when a shell is in the command (`echo 'cd ~' | sh`) or when the command runs git or sets a `GIT_` variable, since git runs many values through a shell (`git -c alias.x='!…'`, `core.pager`, `GIT_EDITOR`, `submodule foreach`, `rebase --exec`); so a git command with a quoted glob that can match `..` (`git commit -m 'match .*'`) is refused too; a newline ends a command as `;` does; `cd` is judged by the word after its options and refused when that word starts with `~`; and a glob part that can match `..` (`.?`, `.*`, `.[.]`) counts as `..` wherever the shell expands it (a quoted glob, as in `find -name '.*'`, is not expanded)." (DR-084.c913) -/
def c913 : Prop := type_of% @AutoSE.SmallModels.ShellReads.scripts_cd_and_globs

/-- "the latest 1,500 characters of text and tool arguments" (DR-084.c901) -/
def c901 : Prop := type_of% @AutoSE.Providers.StreamCheck.repeat_check_linear

/-- "A value glued to a short option is checked as a word of its own, as a value after `=` is: `file -f/etc/hostname`, `sort -o/abs/x` and `cp -t/abs/dir` are refused like `file -f /etc/hostname`." (DR-084.c910) -/
def c910 : Prop := type_of% @AutoSE.SmallModels.GluedOptions.glued_option_values_checked

open AutoSE.SmallModels AutoSE.SmallModels.Shell in
/-- DR-084 item 4 as written before #70: words starting with `~` were resolved like the others
and judged by where they land, so `~/proj/notes.txt`, inside the workspace, passed. -/
def homeWordJudgedByLanding : Prop :=
  refuse false onMachine (some proj) proj ["cat", "~/proj/notes.txt"] = none

/-- Item 4 as written before #70 and DR-084.c6 cannot both hold. -/
theorem home_word_rule_superseded : ¬ (homeWordJudgedByLanding ∧ c6) := by
  rintro ⟨h, h6⟩
  unfold homeWordJudgedByLanding at h
  rw [h6.2.2.2.2.1] at h
  cases h

/-- DR-084 decides: five fixes for small local models: a path missing its leading `/` that exists
inside the workspace is used as such; a streamed reply that keeps repeating itself (its latest
1,500 characters compressing below 12%) is stopped as a malformed call, by both readers through
one check; an error that differs only in a number is not progress; the shell check reads shell
words, quoted arguments, here-documents, `-c` scripts and glued option values, refuses what lands
outside the workspace and every `~` word, and still lets Execute check its work with ordinary
commands; and a command reads no terminal. -/
def spec : Prop := c1 ∧ (c2 ∧ c3 ∧ c901 ∧ c13 ∧ c14 ∧ c15) ∧ (c4 ∧ c5) ∧ (c6 ∧ c7 ∧ c911 ∧ c912 ∧ c913 ∧ c910 ∧ c8) ∧ c10

/-- **DR-084**, the headline. -/
@[dr_claim "DR-084"]
theorem holds : spec :=
  ⟨@AutoSE.SmallModels.rooted_path_used_when_inside, ⟨@AutoSE.SmallModels.every_stream_checks_repetition, @AutoSE.SmallModels.repeating_window_stops, @AutoSE.Providers.StreamCheck.repeat_check_linear, @AutoSE.SmallModels.ollama_runs_the_same_check, @AutoSE.SmallModels.ollama_tool_arguments_counted_as_json, @AutoSE.SmallModels.readers_share_one_check⟩, ⟨@AutoSE.SmallModels.error_digits_replaced, @AutoSE.SmallModels.number_only_error_not_progress⟩, ⟨@AutoSE.SmallModels.home_path_always_refused, @AutoSE.SmallModels.ShellReads.outside_paths_refused, @AutoSE.SmallModels.ShellReads.inner_pieces_checked, @AutoSE.SmallModels.ShellReads.heredocs_found_by_following_quotes, @AutoSE.SmallModels.ShellReads.scripts_cd_and_globs, @AutoSE.SmallModels.GluedOptions.glued_option_values_checked, @AutoSE.SmallModels.ordinary_checks_allowed⟩, @AutoSE.SmallModels.command_reads_no_terminal⟩

end AutoSE.DR.DR_084

