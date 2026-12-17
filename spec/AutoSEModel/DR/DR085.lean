/-
DR-085: Long Commands, and Small-Model Slips Found on the Hackathon Tasks.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-085.toml`, with their reasons:
* DR-085.c31: Measured results of an evaluation run; not a property of the code.
* DR-085.c32: History of a measurement; not a property of the code.
-/
import AutoSEModel.Decisions.D139
import AutoSEModel.SmallModels.ShellReads
import AutoSEModel.Tools.ReadOnly
import AutoSEModel.Tools.Slips

namespace AutoSE.DR.DR_085

/-- "When it is still running and has printed nothing since the model last looked, `process_output` waits up to 120 seconds for a new line or for the end." (DR-085.c1) -/
def c1 : Prop := type_of% @AutoSE.Tools.Slips.waits_for_news

/-- "A process remembers how many lines the model has been shown." (DR-085.c2) -/
def c2 : Prop := type_of% @AutoSE.Tools.Slips.remembers_shown

/-- "A quiet process is reported as still working, with "call process_output again to keep waiting; stopping it throws its work away"." (DR-085.c3) -/
def c3 : Prop := type_of% @AutoSE.Tools.Slips.quiet_reported

/-- "`process_output` with the same id is exempt from the identical-call refusal." (DR-085.c4) -/
def c4 : Prop := type_of% @AutoSE.Tools.Slips.waiting_not_a_repeat

/-- "A look at a process that is still running counts as progress for the no-progress guard, up to 15 looks in one stage (about half an hour); after that the guard judges it like any other call and ends it six looks later." (DR-085.c5) -/
def c5 : Prop := type_of% @AutoSE.Tools.Slips.patient_then_stalled

/-- ""Timed out after 120 seconds" now adds: run it again with `background=true` and wait with `process_output`." (DR-085.c6) -/
def c6 : Prop := type_of% @AutoSE.Tools.Slips.timeout_says_what_to_do

/-- "The tool descriptions say to run anything slow that way." (DR-085.c7) -/
def c7 : Prop := type_of% @AutoSE.Tools.Slips.description_says_background

/-- "up to 10 minutes: `timeout 300 python run.py` runs for 300 seconds, not 120." (DR-085.c8) -/
def c8 : Prop := type_of% @AutoSE.Tools.Slips.own_timeout_honoured

/-- "If the one rewrite fails, the requirements are recorded as `In Progress` (which claims nothing) and the stage ends, instead of running Execute again on files it already changed." (DR-085.c9) -/
def c9 : Prop := type_of% @AutoSE.Tools.Slips.lost_ledger_kept

/-- "This applies only when the run has changed a file through the write tools; an Execute that changed nothing and lost its ledger is run again, as before." (DR-085.c10) -/
def c10 : Prop := type_of% @AutoSE.Tools.Slips.ledger_kept_only_after_a_change

/-- "Plan is still retried; a plan is cheap to redo." (DR-085.c11) -/
def c11 : Prop := type_of% @AutoSE.Tools.Slips.plan_retried

/-- "in its own result (`Warning: agent.py no longer parses as Python (SyntaxError at line N: ...)`). The write still happens." (DR-085.c12) -/
def c12 : Prop := type_of% @AutoSE.Tools.Slips.unparseable_warns

/-- "Appends are not checked, since a file written in parts is incomplete until the last one." (DR-085.c13) -/
def c13 : Prop := type_of% @AutoSE.Tools.Slips.appends_unchecked

/-- "before it is checked, ignoring a stray closing `]` or `}` after a complete array." (DR-085.c14) -/
def c14 : Prop := type_of% @AutoSE.Tools.Slips.stray_brackets_ignored

/-- "**JSON text in `edits` that does not parse says where it breaks:**" (DR-085.c15) -/
def c15 : Prop := type_of% @AutoSE.Tools.Slips.undecoded_text_located

/-- "the only status Plan may use. Execute lines still need theirs." (DR-085.c16) -/
def c16 : Prop := type_of% @AutoSE.Tools.Slips.bare_plan_line

/-- "When the prompt says "do not change any files" (or "don't modify the code", "no changes"), Execute's no-change nudge is off for that run." (DR-085.c17) -/
def c17 : Prop := type_of% @AutoSE.Tools.Slips.no_change_phrases

/-- "A narrower request ("don't edit anything in harness/") keeps the nudge." (DR-085.c18) -/
def c18 : Prop := type_of% @AutoSE.Tools.Slips.narrower_request_keeps_nudge

/-- "**A request that says not to change files is not pushed to change them.**" (DR-085.c19) -/
def c19 : Prop := type_of% @AutoSE.Tools.Slips.no_changes_request_not_nudged

/-- "When `read_file` or `run_command` output holds a left-to-right mark, a zero-width character or a look-alike space, one note says which, how many, where the first one is" (DR-085.c20) -/
def c20 : Prop := type_of% @AutoSE.Tools.Slips.lookalike_spaces_noted

/-- "`run_command("stop_process p1")` fails with exit 127 as before, and adds: "stop_process is one of your tools, not a shell command: call the stop_process tool itself."" (DR-085.c21) -/
def c21 : Prop := type_of% @AutoSE.Tools.Slips.tool_typed_named

/-- "runs at the workspace root, and the result says so." (DR-085.c22) -/
def c22 : Prop := type_of% @AutoSE.Tools.Slips.misremembered_root_said

/-- "Any other path outside is still refused." (DR-085.c23) -/
def c23 : Prop := type_of% @AutoSE.Tools.Slips.other_outside_refused

/-- "Python that writes from inside a script is not caught; writing that script to a file first is." (DR-085.c24) -/
def c24 : Prop := type_of% @AutoSE.Tools.Slips.script_gap_as_documented

/-- "It was removed: a hint the model takes as an order must be right every time, and this one cannot tell a deliberate rename from a slip." (DR-085.c25) -/
def c25 : Prop := type_of% @AutoSE.Tools.Slips.removed_function_warning_absent

/-- "The prompt now says the reply is the note and it is not a file, and the refusal in Design says the same." (DR-085.c26) -/
def c26 : Prop := type_of% @AutoSE.Tools.Slips.design_note_is_reply

/-- "`/dev/null`, `/dev/stdin`, `/dev/stdout`, `/dev/stderr`, `/dev/zero`, `/dev/random` and `/dev/urandom` are now allowed" (DR-085.c27) -/
def c27 : Prop := type_of% @AutoSE.Tools.Slips.harmless_devices

/-- "`read_file`, `edit_file`, `list_files`, `search_files` and `find_files` add "Did you mean harness/llm.py?" when a leading part of the path is a module (`harness/llm/chat.py`), or when a file or folder of the same name exists elsewhere in the workspace (`fab/agent.py` → `agent.py`), up to three." (DR-085.c28) -/
def c28 : Prop := type_of% @AutoSE.Tools.Slips.near_names

/-- "`run_command` in those stages now refuses output redirected to a file, `sed -i`/`perl -i`, `cp`, `mv`, `rm`, `mkdir`, `touch`, `tee`, `patch` and git subcommands that change files, saying to put the change in the plan." (DR-085.c29) -/
def c29 : Prop := type_of% @AutoSE.Decisions.D139.writes_refused_in_reading_stages

/-- "every other path outside is refused as before." (DR-085.c30) -/
def c30 : Prop := type_of% @AutoSE.SmallModels.ShellReads.quoted_outside_path_refused

/-- "`run_command` there runs only `ls`, `cat`, `head`, `tail`, `wc`, `grep`, `find`, `pwd`, `tree`, `file`, `stat`, `git log`, `git show`, `git ls-files`, `git grep` and `python --version`, joined with `|`, `||`, `&&` or `;`; anything else is refused with a message that says what to do instead: put the change in the plan (Plan), or write the design note as the reply (Design)." (DR-085.c33) -/
def c33 : Prop := type_of% @AutoSE.Tools.ReadOnly.only_the_list_runs

/-- "These options, each of which makes one of these programs write or run another program, are refused, written out or abbreviated: `find -exec`, `-execdir`, `-ok`, `-okdir`, `-delete`, `-fprint`, `-fprint0`, `-fprintf` and `-fls`; `tree -o` and `-R`; `file -C`, `-z`, `-Z` and `-p`; and `git --output`, `--ext-diff`, `--open-files-in-pager`, `--exec`, `-O`, `--show-signature`, `--help` and `--remerge-diff`. Git's format options (`--format`, `--pretty`, `--oneline`) and any `%` in a git argument are refused too" (DR-085.c34) -/
def c34 : Prop := type_of% @AutoSE.Tools.ReadOnly.writing_options_refused

/-- "With a POSIX shell, so is anything the shell would redirect, substitute or expand outside quotes: `>`, `<`, `$`, backquotes, wildcards, braces, parentheses, a backslash, `~`, `#`, `!`, a lone `&` and a line break." (DR-085.c35) -/
def c35 : Prop := type_of% @AutoSE.Tools.ReadOnly.shell_specials_refused

/-- "`git status` and `git diff` are not on the list, because they may rewrite `.git/index`; the `git_status` and `git_diff` tools run them without that. Python runs only as `python --version`" (DR-085.c36) -/
def c36 : Prop := type_of% @AutoSE.Tools.ReadOnly.git_index_and_python

/-- "On Windows, where `run_command` runs under cmd.exe, Plan and Design run no command at all: cmd.exe quotes differently, so the reading check only runs on POSIX shells." (DR-085.c37) -/
def c37 : Prop := type_of% @AutoSE.Tools.ReadOnly.windows_runs_nothing

/-- "Options that read a list of names or patterns from another file are refused as well, because the reading check can't see that file: `grep -f`, `--file` and `--exclude-from`, `git grep -f` and `--file`, `git ls-files -X` and `--exclude-from`, `file -f` and `--files-from`, `wc --files0-from`, `find -files0-from`, and `tree --fromfile` and `--gitfile`." (DR-085.c38) -/
def c38 : Prop := type_of% @AutoSE.Tools.ReadOnly.list_files_refused

open AutoSE.Tools.ReadOnly in
/-- "The prefix rule that catches abbreviations also refuses `grep --exclude` and
`--files-with-matches`; `grep -l` and `find -name` do the same work." (DR-085.c39) -/
@[dr_claim "DR-085.c39"]
theorem grep_long_options_refused :
    refusal "grep --exclude x .".toList = some "grep --exclude" ∧
    refusal "grep --files-with-matches x .".toList = some "grep --files-with-matches" ∧
    refusal "grep -l x .".toList = none ∧ refusal "find . -name x".toList = none := by
  decide +kernel

def c39 : Prop := type_of% @grep_long_options_refused

open AutoSE.Tools.ReadOnly in
/-- "`git --diff-merges` and `--dd` are refused with `--remerge-diff`, whatever mode they name."
(DR-085.c40) -/
@[dr_claim "DR-085.c40"]
theorem diff_merges_refused :
    refusal "git log --diff-merges=off".toList ≠ none ∧
    refusal "git log --diff-merges=first-parent".toList ≠ none ∧
    refusal "git log --dd".toList ≠ none := by
  decide +kernel

def c40 : Prop := type_of% @diff_merges_refused

open AutoSE.Tools.ReadOnly in
/-- "A value attached to a git short option is read as more short options, so `git log -Sdef` is
refused where `git log -S def` runs." (DR-085.c41) -/
@[dr_claim "DR-085.c41"]
theorem glued_git_short_option_refused :
    refusal "git log -Sdef".toList ≠ none ∧ refusal "git log -S def".toList = none := by
  decide +kernel

def c41 : Prop := type_of% @glued_git_short_option_refused

open AutoSE.Tools.ReadOnly in
/-- "`rg` is not on the list either: `grep` does the same searches." (DR-085.c42) -/
@[dr_claim "DR-085.c42"]
theorem rg_not_on_the_list :
    refusal "rg x".toList = some "rg is not on the read-only list" ∧
    refusal "grep -rn x .".toList = none := by
  decide +kernel

def c42 : Prop := type_of% @rg_not_on_the_list

/-- DR-085 decides a set of independent fixes for slips a small model made: background
processes are waited on and not taken for repeats or stalls, timeouts say what to do and a
command's own `timeout` is honoured, Execute's work survives a missing ledger, writes that break
Python say so, `edits` sent as JSON text is decoded or located, a plan line without a bracket is
`Not Started`, a no-change request is not pushed, invisible characters and tools typed as
commands are named, paths are forgiven or suggested, and Plan and Design run only commands that
read. Each rule stands alone, so the headline is their conjunction. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c5 ∧ c6 ∧ c7 ∧ c8 ∧ c9 ∧ c10 ∧ c11 ∧ c12 ∧ c13 ∧ c14 ∧ c15 ∧ c16 ∧ c17 ∧ c18 ∧ c19 ∧ c20 ∧ c21 ∧ c22 ∧ c23 ∧ c24 ∧ c25 ∧ c26 ∧ c27 ∧ c28 ∧ c29 ∧ c30 ∧ c33 ∧ c34 ∧ c35 ∧ c36 ∧ c37 ∧ c38 ∧ c39 ∧ c40 ∧ c41 ∧ c42

/-- **DR-085**, the headline. -/
@[dr_claim "DR-085"]
theorem holds : spec :=
  ⟨@AutoSE.Tools.Slips.waits_for_news, @AutoSE.Tools.Slips.remembers_shown, @AutoSE.Tools.Slips.quiet_reported, @AutoSE.Tools.Slips.waiting_not_a_repeat, @AutoSE.Tools.Slips.patient_then_stalled, @AutoSE.Tools.Slips.timeout_says_what_to_do, @AutoSE.Tools.Slips.description_says_background, @AutoSE.Tools.Slips.own_timeout_honoured, @AutoSE.Tools.Slips.lost_ledger_kept, @AutoSE.Tools.Slips.ledger_kept_only_after_a_change, @AutoSE.Tools.Slips.plan_retried, @AutoSE.Tools.Slips.unparseable_warns, @AutoSE.Tools.Slips.appends_unchecked, @AutoSE.Tools.Slips.stray_brackets_ignored, @AutoSE.Tools.Slips.undecoded_text_located, @AutoSE.Tools.Slips.bare_plan_line, @AutoSE.Tools.Slips.no_change_phrases, @AutoSE.Tools.Slips.narrower_request_keeps_nudge, @AutoSE.Tools.Slips.no_changes_request_not_nudged, @AutoSE.Tools.Slips.lookalike_spaces_noted, @AutoSE.Tools.Slips.tool_typed_named, @AutoSE.Tools.Slips.misremembered_root_said, @AutoSE.Tools.Slips.other_outside_refused, @AutoSE.Tools.Slips.script_gap_as_documented, @AutoSE.Tools.Slips.removed_function_warning_absent, @AutoSE.Tools.Slips.design_note_is_reply, @AutoSE.Tools.Slips.harmless_devices, @AutoSE.Tools.Slips.near_names, @AutoSE.Decisions.D139.writes_refused_in_reading_stages, @AutoSE.SmallModels.ShellReads.quoted_outside_path_refused, @AutoSE.Tools.ReadOnly.only_the_list_runs, @AutoSE.Tools.ReadOnly.writing_options_refused, @AutoSE.Tools.ReadOnly.shell_specials_refused, @AutoSE.Tools.ReadOnly.git_index_and_python, @AutoSE.Tools.ReadOnly.windows_runs_nothing, @AutoSE.Tools.ReadOnly.list_files_refused, grep_long_options_refused, diff_merges_refused, glued_git_short_option_refused, rg_not_on_the_list⟩

end AutoSE.DR.DR_085

