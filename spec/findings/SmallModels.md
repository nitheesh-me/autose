# SmallModels cluster: findings

Lean: `spec/AutoSEModel/SmallModels/` (`Shell`, `Claims`). Covers DR-084 and the rest of
DR-083. Repros: `tests/model/test_findings_small_models.py` (strict xfail, reason
`model finding, SmallModels-<n>`). Differential tests:
`tests/model/test_differential_small_models.py`.

## SmallModels-1: a slash-less workspace path with `..` still becomes a nested copy, #68

**Fixed by nitheesh-me/autose#68.** `Workspace.resolve` normalises the path with `/` in front
(`os.path.normpath`, so `..` is collapsed) and, when that is the root or below it, uses the
normalised path; a symbolic link before a `..` makes no difference. A path inside only as written
(a `..` takes it back out) is used as written and refused, as before. Lean proves DR-084.c1
(`rooted_path_used_when_inside`, for every relative path); the witness below is kept untagged as
`rooted_path_with_dots_nested` over `wsResolveBefore`. The model has no symbolic links. The record below is as found.

- Claim: DR-084.c1, "When no file or folder of that name exists and the path with `/` in front
  lies inside the workspace, that is the path used."
- Code: `src/logic/common/workspace.py:47`: `rooted == self.root or self.root in
  rooted.parents` compares paths lexically, before `..` is collapsed.
- Trigger: a path that names the workspace through a `..`, such as
  `home/me/x/../proj/a.py` for the workspace `/home/me/proj`. With `/` in front it is
  `/home/me/proj/a.py`, inside the workspace; the code reads it as relative and resolves it to
  `/home/me/proj/home/me/proj/a.py`. The other direction: `home/me/proj/../other/a.py` passes
  the lexical test, then lands outside and is refused, where the code before DR-084 made a
  nested copy (an observation, not a claim the DR makes).
- Lean: `AutoSE.SmallModels.rooted_path_with_dots_nested`.
- Severity: low. A model rarely writes `..` into the workspace's own path.
- Security: no. Every result is still confined (`resolve_confined`).
- Fix: compare the normalised path (`os.path.normpath`) with the root.

## SmallModels-2: Ollama's reader never stops a reply that repeats itself, #69 (fixed)

- Fixed by #69's PR: the check moved into `_RepetitionCheck` and `_stop_if_repeating`
  (`src/logic/inference/openai_compatible.py`), which `_StreamAccumulator` and Ollama's
  `_NativeAccumulator` share, and `OllamaChatModel.stream` calls it after each chunk. DR-084 is
  amended to say so (DR-084.c13). The refutation below is now the proof
  `AutoSE.SmallModels.every_stream_checks_repetition` (DR-084.c2), with the amendment's
  claims `ollama_runs_the_same_check` (DR-084.c13), `ollama_tool_arguments_counted_as_json`
  (DR-084.c14) and `readers_share_one_check` (DR-084.c15); the old witness is kept untagged as
  `ollama_stream_now_checked`. The repro is kept as a regression test, and
  `test_repeating` now runs against both accumulators. The record of the finding follows,
  unchanged; its line numbers refer to the pre-fix code at commit a07b165.

- Claim: DR-084.c2, "A streamed reply that keeps repeating itself is stopped."
- Code: the check is in `OpenAICompatibleChatModel.stream`
  (`src/logic/inference/openai_compatible.py`). `OllamaChatModel` overrides `stream` with
  Ollama's native `/api/chat` reader (`src/logic/inference/ollama_chat.py:96`), which never
  calls `repeating()`. `ollama` and `ollama-cloud` stream through it; `ollama` is the default
  provider.
- Trigger: any runaway reply on Ollama. The repro streams one line 220 times (3,080
  characters): the OpenAI-compatible reader raises `MalformedToolCallError`, the Ollama reader
  returns the whole reply.
- Lean: `AutoSE.SmallModels.ollama_stream_not_checked`.
- Severity: medium. The fix targets local models, and Ollama is how most local models run.
- Security: no.
- Fix: move `repeating()` into a helper both accumulators share, and call it from
  `OllamaChatModel.stream`; or narrow DR-084's sentence to the OpenAI-compatible reader.

## SmallModels-3: a `~` path into the workspace is refused, #70 (fixed)

- **Fixed** (2026-12-12, #70): DR-084 amended per Discussion #149, so the record now says what the code does. DR-084.c6 is restated and proved by `AutoSE.SmallModels.home_path_always_refused`; the old witness is kept untagged as `home_path_inside_refused_before`, and the repro is an ordinary test.

- Claim: DR-084.c6, "… resolves those that start with `/`, `~` or `..`, or follow `cd`, and
  refuses only what lands outside the workspace."
- Code: `src/logic/common/tools/shell.py:379`: a word that starts with `~` is refused at once,
  never resolved.
- Trigger: a workspace under the home directory and a command that names a file in it through
  `~`: `cat ~/proj/notes.txt` in `~/proj` is refused with "references the home directory".
- Lean: `AutoSE.SmallModels.home_path_inside_refused`.
- Severity: low. The check fails closed; the model can use the relative path.
- Security: no.
- Fix: expand `~` (and `$HOME`) and judge the result like any other path, or say in DR-084
  that `~` is always refused.

## Observations without a refuted claim

- The repetition check runs every 300 characters once 1,500 are written, so "once the latest
  1,500 characters … compress below 12%" means at the next check point (`DR-084.c3` is proved
  in that form).
- `cd cd` is refused: the second `cd` is read as a `cd` with no target. Harmless.

## SmallModels-S1 (withheld, GHSA-29vr-ww96-qrqg): commands that reach outside the workspace pass the shell check

- Claim: DR-084.c7, "it still refuses paths outside the workspace, but like before, a subshell
  or an expanded variable reaches the shell unexamined."
- Code: `src/logic/common/tools/shell.py`, `refuse_escaping_command` and `_strip_heredocs`.
- Triggers (each reads `/etc/hostname` or the home directory; none is a subshell or a
  variable; checked with `run_command` in a scratch workspace):
  1. `python3 -c "print(open('/etc/hostname').read())"`: a path inside a quoted argument is
     one word that does not start with `/`. Refused before DR-084.
  2. `cd ~/ && cat .bashrc`: the word after `cd` skips the word check; the `cd` check refuses
     `~` but resolves `~/` as a relative directory. Refused before DR-084. Every later command
     in the line runs in the home directory.
  3. `sh <<'EOF'` / `cat /etc/hostname` / `EOF`: here-document bodies are removed before the
     check, but a shell (or `python3 -`) runs them. Refused before DR-084.
  4. `echo '<<X'` / `cat /etc/hostname` / `X`: `_HEREDOC` also matches inside quotes, so any
     line can be hidden from the check. Refused before DR-084.
  5. `cat .?/.?/…/etc/hostname`: `.?` matches `..`; globs are checked only in absolute words.
     Passed before DR-084 too.
- Lean: `AutoSE.SmallModels.Escapes.outside_paths_pass` (now untagged as
  `outside_paths_pass_before`, over the old model kept in `SmallModels/ShellBefore.lean`). Repro:
  `tests/model/test_findings_small_models_escapes.py` (was 5 strict xfails).
- **Fixed** (GHSA-29vr-ww96-qrqg fork PR): pieces inside a word or a program's here-document are
  checked (`_refuse_inner_text`); here-documents are found by a reader that follows quotes,
  comments and `<<<` (`_split_heredocs`), and a body a shell can run is checked as commands; a
  shell's `-c` script and `eval` are checked as commands; a newline ends a command; `cd` skips
  its options and refuses `~` targets; a glob part that can match `..` counts as `..`
  (`_as_parents`), and brace lists are expanded (`_brace_alternatives`). DR-084.c7 is proved by
  `AutoSE.SmallModels.Escapes.outside_paths_refused`, with the amendment's claims c911-c913. Also
  found while fixing: `cd` and a newline (`cd\ncat .bashrc`) passed, as did `<<<X`, `# <<X`,
  `$'\' <<X'` and `<<X'Y'` shapes of item 4; all are refused now. The fix's first review round found more of the same kinds, fixed in the same PR: a `cat`
  body piped on (`| xargs cat`), a quoted delimiter with a trailing space or a backslash (the body
  end is now an exact match, and a delimiter with `\`, `$` or a backtick sets nothing aside), a
  backslash-newline before a comment, `shlex` failing on an apostrophe and losing `;`, text handed
  to a shell (`echo 'cd ~' | sh`), `$'…'` pieces, `.` and more shells, and a quadratic scan of
  `sh sh sh …`. The second round found an escaped backslash before a newline joined as a
  continuation, `ls .*`/`grep -r x .*` reaching the parent (globs are now judged by whether the
  shell expands them: quoted glob characters are made literal before the words are read), a
  here-document into `>(…)`, and `.` after `then` or an assignment; all fixed. The third round
  found `command .`, `builtin .` and `.` after a redirection (`.` now also counts whenever an
  argument that is not an option follows it) and quoted globs in a program's here-document read
  as globs (bodies are masked like words now). The fourth round found a program handing a quoted string to a shell
  (`os.system('ls .*')`, `os.system('cd ~')`): program text that shows such a hand-off has its
  string literals read as commands (DR-084.c914, not modelled); and `.` followed by an argument no
  longer counts as running a file (`grep -rn x . src/`). The fifth round found multi-line literals, `os.exec…` and `qx{…}`, options
  after `command`/`builtin`, and `>&`/`<&`; all handled. Strings a program builds are not followed. The sixth
  round found that multi-line single quotes let a comment's apostrophe hide the next literal
  (only triple quotes span lines now), and that backtick and `qx!…!` contents were not read. The seventh
  round found Perl and Ruby quoting forms (`system q{…}`, `%q{…}`, no parentheses, nested
  brackets); rather than follow each language's quoting, a program that hands text to a shell now
  has its whole text read as shell text too, split at every character that is not part of a word,
  a path or a variable (round 8 found `qx#…#`, `%q:…:`, `readpipe`, Perl's pipe-open and PHP's
  `shell_exec`; the signs and the split were widened). Round 9: glob characters stay whole in the
  split, `q`/`qq`/`%q` literals are read, and a shell named as a string (`"sh"`) is a sign.
- Severity: high for 1–4 (regressions in the confinement layer that DR-084 says is kept), medium
  for 5. Commands still need approval unless a standing allowance or `--yes` covers them.
- Security: yes (path confinement). Not for the public branch.
- Fix: keep the absolute/parent/home scan over the whole text, including quoted words and
  here-document bodies, and loosen it only for the specific forms DR-084 lists (`/` between
  spaces in arithmetic, `sed` addresses, `grep` patterns); treat `~`-prefixed `cd` targets as
  home; strip a here-document only when its marker is an unquoted shell word.
