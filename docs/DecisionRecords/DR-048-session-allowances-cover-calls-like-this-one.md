# DR-048: "Allow for This Session" Covers Calls Like This One, Not the Whole Tool

- **Status:** Accepted
- **Date:** 2026-10-18
- **Decision owners:** AutoSE maintainers
- **Scope:** new `src/logic/common/allowances.py` (`Allowance`, `AllowanceOffer`, `offer_for`); the bridge's `_Live.allowances`, `resolve_approval`, `revoke_allowance` and the approval payload in `src/gui/bridge.py`; `POST /api/allowances` (`id`); the approval card and allowance chips in `src/gui/static/app.js`; `TerminalApprovalGate` in `src/tui/approval.py`. Refines DR-044 and the terminal's "always allow"; DR-012's gate is unchanged. Amended so a standing yes for a command covers that exact command (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): `normalise`, `_contexts`, `_once_reason`, `offer_for`, `standing_for` and `allowance_for_rule` in `allowances.py`; the "Always allow" button, the Allowed page and its help text in `app.js` and `index.html`. Amended so that without a sandbox no allowance covers a command (GHSA-29vr-ww96-qrqg, DR-086): `commands_confined`, `offer_for` and `standing_for`.

## Context

DR-044 let the dashboard answer an approval with "allow for this session", as
the terminal's `a` already did, and recorded the weakness: the allowance was per
tool. Saying yes to `pytest` for the session said yes to `run_command`, which
runs any shell command — `rm -rf`, `curl … | sh`, `git push`. The person reading
the card sees one command and approves a category they did not see. DR-044
deferred "allow by command pattern"; this record makes that decision.

## Decision

One rule, in `logic/`, read by every adapter: `offer_for(request)` returns what
a standing yes for this call would cover, or why it can only be answered once.

- **Commands** are covered by their leading words: the program, plus its
  subcommand for tools that have them (`git status`, `npm run test`), plus the
  script or module for interpreters (`python manage.py`, `python -m pytest`),
  recursively through runners (`uv run pytest`). A later command is covered only
  when the same derivation gives the same words, so `git status` does not cover
  `git push`, and every rule that refuses an offer also refuses a match.
- **Only once**, with the reason shown, for: shell syntax (`;`, `&&`, `|`,
  redirects, `$(…)`, backticks); leading environment assignments; wrappers that
  run an arbitrary command (`sudo`, `env`, `xargs`, `sh`, `bash`, `ssh`, …);
  inline code (`python -c`, `node -e`); options before a subcommand
  (`git -C elsewhere …`); container and remote execution (`docker run`,
  `kubectl exec`); and commands that delete, change permissions, stop
  processes, reach the network or publish (`rm`, `chmod`, `kill`, `curl`,
  `git push`, `git reset`, `npm publish`, …).
- **Page fetches** are covered by host: "pages on docs.python.org".
- **Other gated tools** (`web_search`, and the edit tools when a workspace
  gates them) are covered as a whole, as before.

In the dashboard the button reads "Allow `pytest …` for this session"; a call
with no offer shows "Only once:" and the reason instead of the button. Allowing
answers any waiting call the new allowance covers. Chips under "Needs you" name
what is allowed and revoke one allowance each. In the terminal, `a` on a
call with no offer runs it once and says why the next one will still ask.

**Amended (2026-12-12, GHSA-6r79-m84v-487c and GHSA-h364-hrpq-qcrq):** A standing yes for a
command covers that exact command. Deciding from a command's words which other commands are
"like it" kept covering commands nobody approved: each review of a longer list of wrappers,
destructive commands, writing options and subcommand actions found more (an abbreviated option,
`sort --out=f`; a brace or `$'…'` that becomes an option, `git diff {--output=f,HEAD}`; an option
that runs a program, `git fetch --upload-pack=…`; a glob that becomes `..`, `cat .[[:punct:]]/x`).
That approach is given up.

An allowance only admits the approved command: a later command is covered only when its text, normalised, is the text that was approved (the ends stripped and, on a single line, each run of spaces and tabs outside quotes and comments made one space). A call with a `cwd` other than the workspace root (absent, empty or `.`) gets no standing yes, since an allowance holds only the command's text.
Nothing else may differ: not an argument, a redirect, output shaping, a trailing `&` or leading
`nohup`, or one part of a chain. A chain is one command. A command over several lines is
compared as written.

A command with a shell expansion whose result is not in its text is only once, and no allowance covers it: outside quotes `$`, a backtick, `*`, `?`, `[`, `{`, `~`, `\`, `!`, `<(`, `>(`, `@(`, `+(`, `<<` (a here-document) or `((` (arithmetic); inside double quotes `$`, a backtick or `\`.
Single-quoted text and comments are literal, but a here-document's body expands and `#` in
arithmetic is no comment, so both are only once whatever follows. This is the shell's own fixed list of expansions,
not a list of programs or options: such a command can mean something else on the next run, and
the workspace checks of `run_command` read only the words as written, so a person reads every
run of it. The once-only note says so ("it expands * (a file-name pattern), whose result is not
in the command's text and can change from one run to the next").

A rule written by hand is held to the same rule: it is the allowance a card for that command would give, so it covers exactly the command it names.
A saved command rule keeps its format and now means exactly that command: a rule `pytest` covers `pytest`, not `pytest -q`.
This narrows rules saved before (DR-057); none is widened. Page fetches (by host) and the other
gated tools (as a whole) are unchanged.

The derivation above (leading words, subcommands, scripts, runners) and the "only once" list
no longer apply, nor do the parts of DR-050 (output shaping set aside, rules as leading words),
DR-052 (chains judged part by part) and DR-062 (the trailing `&` set aside) about how
allowances match. Two cases are outside what an allowance can decide: a read outside the
workspace by a command written out in full (a person read it when it was approved), and a
covered command whose files the agent later edits (`python gen.py` run again after `gen.py`
changed runs the new script). The sandbox of nitheesh-me/autose-ghsa-29vr-ww96-qrqg#2 contains
part of them, and only where bubblewrap is available (Linux with user namespaces; not macOS,
not Windows): it hides the home directory's secrets and blocks writes outside the workspace. It
does nothing about a re-run script that deletes or rewrites files inside the workspace.

**Amended (2026-12-12, GHSA-29vr-ww96-qrqg, DR-086):** Without a sandbox, no allowance admits a `run_command` call: `offer_for` gives a command no standing yes, with the reason "commands do not run in a sandbox here, so every command is shown to you", and `standing_for` finds none for it, whatever allowances are held. A rule written by hand is still checked against the command's text alone, so rules are kept and cover their command again once a sandbox is there. Page fetches and the other gated tools are unchanged.

## Consequences

### Positive

- The scope of a standing yes is what the card shows, not a category behind it.
- Common loops — running the tests, checking `git status`, reading one docs
  site — still need one decision.

### Negative

- The rules are word checks, not a sandbox. `pytest` with a hostile
  `conftest.py`, or a project script that deletes files, is still allowed once
  its leading words are.
- Some safe commands get no offer (anything piped), and some lists (wrappers,
  destructive commands) will need additions as they are met.

### Mitigations

- Every allowed call is still recorded as an approval event, and the chips show
  what runs unasked, with one-click revoke.
- The lists live in one module with a test per rule.

## Alternatives considered

### User-written glob patterns ("allow `pytest *`")

Rejected for now. A pattern box needs its own language and a preview of what it
matches, and the common case is "this command, again", which the derivation
gives without typing.

### Keep per-tool allowances and warn on the button

Rejected. A warning on a button people click to stop being asked is read once.
