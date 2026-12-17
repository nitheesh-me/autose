# DR-085: Long Commands, and Small-Model Slips Found on the Hackathon Tasks

- **Status:** Accepted — found and measured on qwen3.5-4b with the SustAInd hackathon tasks and the general task suite
- **Date:** 2026-12-04
- **Decision owners:** AutoSE maintainers
- **Scope:** `process_output` and `run_command` (`src/logic/common/tools/background.py`, `shell.py`), the repeat guard in `BaseAgent` (`src/logic/common/agent.py`), the stage runner (`src/logic/workflows/staged.py`, `stages.py`), the ledger parser (`src/logic/requirements.py`), and the write tools (`editing.py`, `filesystem.py`, new `syntax.py`, `invisible.py`), and the not-found message (`filesystem.py`). Amended for Plan and Design's read-only allowlist (#59).

## Context

The hackathon asks people to change an agent whose only check is `python run.py`, which calls a model dozens of times and takes minutes. Running AutoSE (craft, no Validate, DR-083) on those tasks with qwen3.5-4b, the runs that failed had one thing in common: the model never saw the result of its own change. `run.py` was stopped at the two-minute limit; started in the background, it was looked at after three seconds, showed no output yet (it prints once per question), and was stopped. A third look with the same arguments was refused as a repeat. The model then finished with an agent that crashed or found nothing.

The same runs showed smaller slips that each cost minutes: Execute re-run from scratch because its report lacked the ledger section, an unparseable `agent.py` left behind, `edits` sent as a JSON string, the model's own `timeout 300` overridden, plan lines without their `[Not Started]` bracket, an iPhone chat full of invisible left-to-right marks, and an explain-only request ("do not change any files") nudged into editing `agent.py`.

## Decision

1. **Looking at a background process waits for news.** When it is still running and has printed nothing since the model last looked, `process_output` waits up to 120 seconds for a new line or for the end. (60 seconds was tried first: the 4B gave up after two quiet looks on a `run.py` question that needed three minutes.) A process remembers how many lines the model has been shown. A quiet process is reported as still working, with "call process_output again to keep waiting; stopping it throws its work away".
2. **Waiting is not a repeat, and not a stall.** `process_output` with the same id is exempt from the identical-call refusal. A look at a process that is still running counts as progress for the no-progress guard, up to 15 looks in one stage (about half an hour); after that the guard judges it like any other call and ends it six looks later. Before this, a full `run.py` that printed nothing for seven minutes was stopped as "learned nothing new" while the model was waiting correctly.
3. **A timeout says what to do.** "Timed out after 120 seconds" now adds: run it again with `background=true` and wait with `process_output`. The tool descriptions say to run anything slow that way.
4. **A command's own `timeout N` is honoured,** up to 10 minutes: `timeout 300 python run.py` runs for 300 seconds, not 120.
5. **Execute's work is kept when its report has no ledger.** If the one rewrite fails, the requirements are recorded as `In Progress` (which claims nothing) and the stage ends, instead of running Execute again on files it already changed. This applies only when the run has changed a file through the write tools; an Execute that changed nothing and lost its ledger is run again, as before. Plan is still retried; a plan is cheap to redo.
6. **A write that leaves Python unparseable says so** in its own result (`Warning: agent.py no longer parses as Python (SyntaxError at line N: ...)`). The write still happens. Appends are not checked, since a file written in parts is incomplete until the last one.
7. **`edits` sent as JSON text is decoded** before it is checked, ignoring a stray closing `]` or `}` after a complete array.
8. **A plan line without its status bracket is read as `Not Started`,** the only status Plan may use. Execute lines still need theirs.
9. **A request that says not to change files is not pushed to change them.** When the prompt says "do not change any files" (or "don't modify the code", "no changes"), Execute's no-change nudge is off for that run. A narrower request ("don't edit anything in harness/") keeps the nudge.
10. **Characters that do not show are named.** When `read_file` or `run_command` output holds a left-to-right mark, a zero-width character or a look-alike space, one note says which, how many, where the first one is, and that a regex must allow for it (`\u200e?`). The iPhone chat in the change request has 72 left-to-right marks; the 4B wrote 20 regexes that missed them.
11. **A tool typed as a shell command is named.** `run_command("stop_process p1")` fails with exit 127 as before, and adds: "stop_process is one of your tools, not a shell command: call the stop_process tool itself."
12. **A misremembered workspace path runs in the workspace.** An absolute `cwd` outside the workspace whose last part is the workspace folder's own name (`/home/x/pro-ab/run-ab/runs/t/ws` for a workspace at `/home/x/pro-ab/runs/t/ws`) runs at the workspace root, and the result says so. Any other path outside is still refused. The 4B sent such a path ten times in a row in one run.
13. **Plan and Design cannot write through the shell.** They were read-only by their tools (DR-008), but `run_command` let them write anyway, and on the change request Plan rewrote `agent.py` with `cat > agent.py << EOF` and `sed -i` before Execute began, then stalled. `run_command` in those stages now refuses output redirected to a file, `sed -i`/`perl -i`, `cp`, `mv`, `rm`, `mkdir`, `touch`, `tee`, `patch` and git subcommands that change files, saying to put the change in the plan. Python that writes from inside a script is not caught; writing that script to a file first is.
14. *(Withdrawn.)* A warning when a write removed a top-level function ("answer() no longer defined; if anything calls it, put it back") was tried after one hackathon run lost its `answer()`. On the general suite it fired on a rename task (`getUsr` → `get_user`) and the 4B obeyed, adding `getUsr = get_user` back, which failed the task's check that the old name is gone. It was removed: a hint the model takes as an order must be right every time, and this one cannot tell a deliberate rename from a slip.
15. **Design is told its note is its reply.** Design's prompt said "produce a design note", and the 4B tried to save it as `DESIGN.md` or `design_note.md` through the shell; refused with "put the change in the plan", it tried six more times and stalled. The prompt now says the reply is the note and it is not a file, and the refusal in Design says the same.
16. **JSON text in `edits` that does not parse says where it breaks:** the character, the 40 characters before it, that a quote or backslash is probably not escaped, and to send the array itself or smaller edits. Six edits in rounds 3 and 4 broke on a regex inside a long `new_str` and were told only "must be an array".
17. **`/dev/null` is not outside the workspace.** `run_command` refused `find . -name x 2>/dev/null` (and any command naming `/dev/null`) as an absolute path outside the workspace; 15 commands were refused this way across both machines. `/dev/null`, `/dev/stdin`, `/dev/stdout`, `/dev/stderr`, `/dev/zero`, `/dev/random` and `/dev/urandom` are now allowed; every other path outside is refused as before.
18. **A path that is not there names what probably was meant.** `read_file`, `edit_file`, `list_files`, `search_files` and `find_files` add "Did you mean harness/llm.py?" when a leading part of the path is a module (`harness/llm/chat.py`), or when a file or folder of the same name exists elsewhere in the workspace (`fab/agent.py` → `agent.py`), up to three. About a third of the 66 not-found errors in the hackathon runs were of these two kinds.

**Amended (2026-12-12, #59):** In Plan and Design the refusal list of item 13 became an allowlist (Discussion #139). `run_command` there runs only `ls`, `cat`, `head`, `tail`, `wc`, `grep`, `find`, `pwd`, `tree`, `file`, `stat`, `git log`, `git show`, `git ls-files`, `git grep` and `python --version`, joined with `|`, `||`, `&&` or `;`; anything else is refused with a message that says what to do instead: put the change in the plan (Plan), or write the design note as the reply (Design). These options, each of which makes one of these programs write or run another program, are refused, written out or abbreviated: `find -exec`, `-execdir`, `-ok`, `-okdir`, `-delete`, `-fprint`, `-fprint0`, `-fprintf` and `-fls`; `tree -o` and `-R`; `file -C`, `-z`, `-Z` and `-p`; and `git --output`, `--ext-diff`, `--open-files-in-pager`, `--exec`, `-O`, `--show-signature`, `--help` and `--remerge-diff`. Git's format options (`--format`, `--pretty`, `--oneline`) and any `%` in a git argument are refused too, because git's format options can run another program. Options that read a list of names or patterns from another file are refused as well, because the reading check can't see that file: `grep -f`, `--file` and `--exclude-from`, `git grep -f` and `--file`, `git ls-files -X` and `--exclude-from`, `file -f` and `--files-from`, `wc --files0-from`, `find -files0-from`, and `tree --fromfile` and `--gitfile`. The list is what reading each program's options found; an option not on it is not refused by name. The prefix rule that catches abbreviations also refuses `grep --exclude` and `--files-with-matches`; `grep -l` and `find -name` do the same work. `git --diff-merges` and `--dd` are refused with `--remerge-diff`, whatever mode they name. A value attached to a git short option is read as more short options, so `git log -Sdef` is refused where `git log -S def` runs. With a POSIX shell, so is anything the shell would redirect, substitute or expand outside quotes: `>`, `<`, `$`, backquotes, wildcards, braces, parentheses, a backslash, `~`, `#`, `!`, a lone `&` and a line break. On Windows, where `run_command` runs under cmd.exe, Plan and Design run no command at all: cmd.exe quotes differently, so the reading check only runs on POSIX shells. `git status` and `git diff` are not on the list, because they may rewrite `.git/index`; the `git_status` and `git_diff` tools run them without that. Python runs only as `python --version`, so the gap item 13 names, a script that writes from inside Python, is closed in these stages. `rg` is not on the list either: `grep` does the same searches.

**Amended (2026-12-17):** The result of a write to a Python file also names the functions and classes the file defined before and no longer does. The write still happens; a rename is named too, so the wording asks only to put back what was not meant to go.

## Consequences

- A small model can see the F1 of its change on tasks where checking takes minutes, and stop on a crash it would otherwise not notice.
- Looking at a quiet server's output can take up to 120 seconds once nothing new is printed.
- A run whose Execute report is unreadable ends with `In Progress` requirements rather than a second Execute; the person reads the report and the diff.
- The tool list grew by two sentences; the smallest supported window (4,096 tokens) still fits.
- On the general suite (11 tasks, 3 runs each, qwen3.5-4b on one A4000) the old code passed 28 of 33, items 1–5, 9, 13 and 17 alone 26 of 33, and all items but 14 31 of 33, with runs about a fifth shorter. Without items 6–8, 10–12, 15, 16 and 18 the 4B slipped on three tasks the other two versions passed every time; with three runs a task, one or two passes either way can be chance.

## Alternatives considered

### A 60-second wait for `process_output` (item 1)

Tried first and replaced by 120 seconds: the 4B gave up after two quiet looks on a `run.py` question
that needed three minutes.

### Run Execute again after it lost its ledger (item 5)

Rejected when the run has changed a file through the write tools: Execute would run again on files
it already changed. Plan is still retried, since a plan is cheap to redo.

### Warn when a write removes a top-level function (item 14)

Tried and withdrawn: a hint the model takes as an order must be right every time, and this one
cannot tell a deliberate rename from a slip.

### A list of refused commands for Plan and Design (item 13)

Replaced by an allowlist (#59, amendment above).
