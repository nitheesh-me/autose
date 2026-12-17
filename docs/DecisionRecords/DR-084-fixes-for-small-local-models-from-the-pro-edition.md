# DR-084: Five Fixes for Small Local Models, Carried Over from the Pro Edition

- **Status:** Proposed — measured on the Pro edition with qwen3.5-9b; to be confirmed on this edition with DR-083
- **Date:** 2026-12-03
- **Decision owners:** AutoSE maintainers
- **Scope:** `Workspace.resolve` (`src/logic/common/workspace.py`), `BaseAgent._is_new_evidence` (`src/logic/common/agent.py`), the streaming readers (`src/logic/inference/openai_compatible.py`, and Ollama's in `src/logic/inference/ollama_chat.py`), and `run_command` and `refuse_escaping_command` (`src/logic/common/tools/shell.py`). Amended for Ollama's reader (#69), for values glued to short options (GHSA-xh7p-7qm4-2rm3), for quoted paths, here-documents, `cd` and globs (GHSA-29vr-ww96-qrqg), and for the sandbox (DR-086).

## Context

With Validate gone (DR-083), Execute checks its own work by running it, so the shell check and the loop guards matter more. Running the Pro edition's craft suite on qwen3.5-9b found five failures that are not tied to any stage, and the same code exists here. Each was fixed there and kept after an ablation.

## Decision

1. **A workspace path written without its leading slash means the workspace.** qwen writes `home/me/proj/app.py` for `/home/me/proj/app.py`. Read as relative, that made a nested copy of the whole path inside the workspace. When no file or folder of that name exists and the path with `/` in front lies inside the workspace, that is the path used. In the ablation this cut calls from 747 to 440 at the same correctness.
2. **A streamed reply that keeps repeating itself is stopped.** Once the latest 1,500 characters of text and tool arguments compress below 12% of their size, the stream raises a malformed-call error and DR-039's retry asks again with the reason. Real runaways compressed to 0.02–0.09; ordinary code and commands to 0.3–0.5.
3. **An error that differs only in a number is not progress.** Digits in error results are replaced before the no-progress digest, as elapsed times already were. A model asking for process `p473`, then `p474`, ... otherwise looked new every round; one Pro run went 1,089 rounds.
4. **A shell path is judged by where it lands.** The command check read any `/` after a space, quote or `=` as an absolute path, so `print(10 / 2)`, a `sed` address and `grep "/api"` were refused, and so was every `cd`. It now reads shell words (here-document bodies excluded), resolves those that start with `/` or `..`, or follow `cd`, and refuses what lands outside the workspace; a word that starts with `~` is refused without being resolved, wherever it would land. It is still not a sandbox.
5. **A command gets no terminal input, and output that is not UTF-8 is shown.** `run_command` inherited AutoSE's stdin, so an interactive program waited on the keyboard until the timeout, and strict decoding turned a binary file into a crash (21 calls in the qwen runs). It now uses `stdin=DEVNULL` and `errors="replace"`, as background processes already did.

**Amended (2026-12-08, #69):** Ollama's own reader now runs the same check. `ollama`, the default provider, and `ollama-cloud` stream through `OllamaChatModel.stream` (`src/logic/inference/ollama_chat.py`), Ollama's native `/api/chat` reader, which had no such check, so on them a runaway reply ran to the output cap. Both readers now share one check (`_RepetitionCheck` and `_stop_if_repeating` in `openai_compatible.py`). A tool call Ollama sends whole is counted by its arguments' JSON text.

**Amended (2026-12-12, #70):** The check never resolves `~`: any word that starts with it is refused, even one that would land inside the workspace. Item 4 above now says so; before, it said `~` paths were resolved like the others (Discussion #149).

**Amended (2026-12-12, GHSA-xh7p-7qm4-2rm3):** A value glued to a short option is checked as a word of its own, as a value after `=` is: `file -f/etc/hostname`, `sort -o/abs/x` and `cp -t/abs/dir` are refused like `file -f /etc/hostname`. The letters after one dash are read as options up to the first other character, and what follows is the value when it starts with `/`, `~` or `.` (so `cut -d/` is refused, as `cut -d /` is). Every word is checked, a `cd`'s target too (the word after `cd` was skipped, so `grep cd -f/etc/hostname` passed); the `cd` check still judges where a `cd` goes. A backslash before a newline joins the lines before the words are read; a backslash a command ends in is dropped; and a command whose quotes do not balance is read both with its quotes as spaces and with them removed.

**Amended (2026-12-12, DR-086):** Where a sandbox is available, every command now runs inside one, and that, not this check, is what keeps a command in the workspace. The check still runs first and refuses what it recognises; where there is no sandbox it is still the only confinement, with the gaps item 4 and the consequences below describe.

**Amended (2026-12-12, GHSA-29vr-ww96-qrqg):** Item 4 let five kinds of command reach outside the workspace although none is a subshell or an expanded variable; the check now reads them. A path inside a quoted argument, or in a here-document that a program other than a shell reads, is checked too, piece by piece, as a word is: `python3 -c "print(open('/etc/hostname').read())"` is refused again, as it was before this decision; a piece of slashes only (`10 / 2`) and a `~` that is neither a quoted `'~'` nor the start of `~/` are not paths. A here-document is found by following the shell's quotes, comments and here-strings (`<<<`), and a delimiter the check does not take apart exactly as every shell would (one with a backslash, `$` or a backtick) sets nothing aside; a body is read as commands when a shell in the same command can run it (`sh <<EOF`, `cat <<EOF | sh`), and not at all when `cat` or `tee` only writes it to a file. A shell's `-c` script and what `eval` runs are read as commands, and so is any word that holds a command when a shell is in the command (`echo 'cd ~' | sh`) or when the command runs git or sets a `GIT_` variable, since git runs many values through a shell (`git -c alias.x='!…'`, `core.pager`, `GIT_EDITOR`, `submodule foreach`, `rebase --exec`); so a git command with a quoted glob that can match `..` (`git commit -m 'match .*'`) is refused too; a newline ends a command as `;` does; `cd` is judged by the word after its options and refused when that word starts with `~`; and a glob part that can match `..` (`.?`, `.*`, `.[.]`) counts as `..` wherever the shell expands it (a quoted glob, as in `find -name '.*'`, is not expanded). Program text that hands a string to a shell (`system`, `exec`, `popen`, `subprocess`, `spawn`, `child_process`, `readpipe`, `shell_exec`, `passthru`, a pipe at a string's edge, a shell named as a word of its own (`"sh"`, `qw(rbash -c)`, `/bin/bash`; so a string that only mentions a shell next to an outside path, such as `print('sh ~')`, is refused too), backticks, `qx`, `%x`) has its string literals read as commands, and its whole text too, split into commands at every character that is not part of a word, a path, a variable or a glob, so no quoting form hides one (such a program is refused if any fragment of it reaches outside, ` / ` included); a string the program builds (`'/et' + 'c'`, an escape such as `\x2f`) is not followed. A file a command writes and a program other than a shell then reads or runs, in the same command or a later one (`python3 x.py`), and a place a program works out for itself (`os.chdir('/')` and then a relative path), are still not read; the Consequences now say so.

## Not carried over

- Spark as the default tier, escalating to craft: a product change, not a fix; to be decided on its own.
- Recovering rounds lost to hidden reasoning, and replies Ollama's gemma4 parser dropped: specific to gemma4.
- Stopping to ask ("CANNOT PROCEED") and checking claims against the journal: large; worth a separate change, especially for 4B models that stop in Plan.
- The write checks (ambiguous-match line numbers, parse check on every write, twice-escaped quote repair): large, and found with gemma4 and spark, not with qwen in craft.
- Validate sizing, the loop-guard trim and the ledger changes: about Validate, which no tier runs now.

## Consequences

- Fewer wasted rounds on the three failures qwen hits most (lost paths, runaway replies, number-only errors).
- Execute can check its work with ordinary commands (`cd`, inline Python, here-documents) without being refused.
- The shell check now accepts some text it refused before; it still refuses paths outside the workspace, but like before, a subshell or an expanded variable reaches the shell unexamined, and so do a file a command writes and a program other than a shell then reads or runs, and a place a program works out for itself (amended for GHSA-29vr-ww96-qrqg).

## Alternatives considered

The "Not carried over" section above lists the Pro edition's other fixes this record did not carry
over, each with its reason. Of this record's own choices, three were replaced by amendments: `~`
paths were resolved like the others before #70 and are now refused; item 4's relaxation for quoted
arguments was partly reversed by GHSA-29vr-ww96-qrqg; and where a sandbox runs (DR-086) it, not this
check, keeps a command in the workspace.
