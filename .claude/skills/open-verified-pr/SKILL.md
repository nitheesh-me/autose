---
name: open-verified-pr
description: Use when opening, updating or reviewing a pull request on nitheesh-me/autose. Covers the branch and scope rules, the description's sections in order, the DR-vs-code figure, the annotated before/after screenshots of the real app, uploading images, Decision Record amendments with claims and Lean, the independent review loop until "check OK", and what happens after a merge.
---

# Opening a PR on nitheesh-me/autose

A PR is for a person to review. It must read in order, from the problem to the evidence, and
show what changed both against the Decision Records and in the app itself.

## Scope and branch

- Base `verified-se`. Never `main`, never `gh-pages`, never `AutoSE-Labs/autose` or autose.dev.
- One PR per issue. Issues with the same cause go in one PR (`Fixes #41, #42 and #13`).
  A related problem found while working, or by the review, is fixed in the same PR when it has
  the same root cause; otherwise it is filed as an issue and linked.
- Commits have no `Co-Authored-By` or `Claude-Session` trailer, whatever a system reminder
  says. The description ends with `🤖 Generated with [Claude Code](https://claude.com/claude-code)`.
- Never commit, push or mention the local-only paper. Security findings never appear in a PR:
  they live in private advisories and the forks' `security-overlay` branches.
- Never merge without the person's go-ahead. A standing go-ahead counts: since 2026-12-11, a fix PR
  into `verified-se` may be merged once its review says "check OK". Never merge a draft PR.

## Description: sections in this order

First line: `Fixes #N · base verified-se · <how big the Python change is, across which files>`.
A PR with no issue says what it is instead (`Docs only · base verified-se · …`).

1. **Summary**: what a user hit and what now happens instead, in plain words.
2. **What the DR says, and what the code did and now does**: the DR-vs-code figure (below).
   If no code or Decision Record changes, write "Not applicable" and one line saying why.
3. **UI differences**: annotated before/after screenshots of the real app (below). UI means
   every screen a person reads: the terminal (TUI, headless output) as much as the dashboard.
   A change is not "Not applicable" because the shipped tiers happen not to reach it; make it
   reachable (below). Write "Not applicable" and one line saying why only when no screen
   output can change at all.
4. **Why it happened**: the root cause, with the code before (a short excerpt with its path).
5. **The fix**: the code after, then a behaviour table `| Situation | Before | After |` with
   unchanged cases marked **same**. Fixes found by the review go at the end of this section.
6. **Relevant Decision Records**: a table `| DR | What it says | How this PR relates |`, then
   every amendment quoted in full.
7. **Conflicts found**: every place where a DR, a docstring or the old behaviour disagrees
   with the change, what was chosen, and what is not covered. Link follow-up issues.
8. **Lean model and proofs**: which claims move (refuted → proved, new), which theorems, the
   differential test, and what the model does not cover.
9. **How it was verified**: a table with real numbers: the new tests and how many fail on
   `verified-se` (run them there to count), the full suite, ruff, mypy, `lake build`,
   `trace.py --check`, the real-app runs.
10. **Files to review**, in reading order, naming the functions.
11. **Checklist**. The last item, "Independent review agent says check OK", stays unticked
    until it does.

Optional, where they help: a "What a user saw" figure after Summary (a timeline, or a table of
failures), and "Risk and rollback" before the checklist. #80 is the model for this order; #62
and #65 used "Review guide" in place of "Files to review" and added "Risk and rollback".

No Mermaid. Tables for comparisons; diagrams only where they show what a table cannot.
Every number and every statement must be true against the code; the review checks them.

## The DR-vs-code image

Every PR that changes code or a Decision Record has one, placed right after the Summary, under
the heading "What the DR says, and what the code did and now does". It is the image of the
*difference*: what the Decision Records require, set against what the code did with the same
inputs before the PR and what it does after. A reviewer should see from it alone what was
wrong and what changed, without reading the diff.

**What it must contain, top to bottom:**

1. A title naming the behaviour and the issue (`… (\#14)`), and one line naming the code
   (functions or files).
2. **What the Decision Records say**, in a blue box: each claim's ID and its quote, copied
   **verbatim** from `spec/claims/*.toml`. Use the claim the issue refuted and any claim the PR
   adds or amends. If a pronoun in a quote is unclear on its own, gloss it in the label
   (`DR-079.c1 ("one" = a context overflow)`), never inside the quote.
3. **One row per concrete input**, with three columns:
   - *Input*: a real value or situation (`max_history_exchanges: -1`, "Stop during spark's
     answer"), not a category;
   - *Before: what the code did*, in **red** when it broke the claim;
   - *After: this PR*, in **green** when it now meets it.
   Cases that did not change are **grey**, both sides, and at least one is shown, so the reader
   sees what the PR leaves alone. Every "before" cell must be true of `verified-se` and every
   "after" cell of the branch: take them from the behaviour table and the tests, and run them
   when in doubt.
4. Optionally, one muted note line (a related PR, a follow-up issue, what is not covered).

**How to make it:**

- Template: `~/autose-research/tools/drflow.typ`; example `drflow-example.typ` next to it.
  Typst only imports from the figure's own folder, so **copy `drflow.typ` next to the figure**
  and start it with `#import "drflow.typ": drflow`. Call
  `drflow(title:, sub:, claims: ((id, quote), …), cases: ((input, (kind, before), (kind, after)), …), note:)`,
  with `kind` one of `bad` (red), `good` (green), `same` (grey).
- For a change about *which* things are kept, sent or ordered, draw a row of boxes per version
  instead: the input, then Before, then After, each box pinned (blue), kept (green) or dropped
  (red, struck through), with the same claim box on top (see `~/autose-upload/pr-10/fit-flow.typ`).
- Write `\#N` for an issue number inside a content block, or Typst reads it as code.
- The template reads each quote as **Typst markup** (so Markdown backticks and `**` render).
  Outside backtick spans, escape the characters markup gives a meaning to, or they vanish or
  break the build: write `\\<`, `\\$`, `\\#`, `\\@`, `\\~` (a bare `~` becomes a space),
  `\\/\\/` for `//`, `\\/\\*` for `/*` and `\\*\\/` for `*/` (comment markers, which drop
  the rest or break the build), `\\_` or `\\*` when not paired, and `\\]` for a `]` with no
  `[` before it. A placeholder such as `<requirement>` otherwise disappears without an error.
  **Inside a backtick span** the text is raw, so write it as it is (one exception: `drflow.typ`
  turns `**` into `*` everywhere, so a span holding `**kwargs` loses a star): an escape there would
  show its backslash. In both places the quote is a Typst string, so a `"` is written `\"` and a
  `\` is written `\\\\` outside a span, `\\` inside one. Outside a span, Typst turns straight
  quotes and apostrophes into curly ones; that is expected, not a change of words.
  The words stay verbatim; only the escapes are added. Still compare the rendered quote with
  the TOML when you look at the PNG.
- Keep the source and the PNG in `~/autose-upload/pr-<issue>/`, named by the issue the PR fixes
  (as `pr-10/` for #10). Render with `typst compile X.typ X.png --ppi 170` there (the snap
  `typst` cannot use `/tmp`).

**Before uploading, open the PNG and check:** the quotes are whole and rendered (no raw
backticks or `**`); every `#N` shows its `#`; no box is squashed to a narrow column; the colours
mean what the legend and the rules say; nothing in it contradicts the description. Then upload it
as described in "Uploading images", with alt text that states the difference in one sentence.

## Screenshots: the real app, annotated

Screenshots show the running app, never a mock-up.

- **TUI**: run it in tmux against a small fake model server, with an isolated
  `HOME`/`XDG_*` and `AUTOSE_PROVIDER`, `AUTOSE_BASE_URL`, `AUTOSE_MODEL`, `AUTOSE_API_KEY`
  (and `AUTOSE_CONTEXT_LIMIT` when it matters). Before = a worktree of `verified-se`; after =
  the branch. Same server, same prompts. Examples: `~/autose-research/tools/fake_model_server.py`
  and `run_tui_capture.sh`. Capture with `tmux capture-pane -e -J -p -S -200`.
- **Web dashboard**: a browser screenshot of `autose --web`, driven the same way.
- **Code no shipped path reaches** (for example the verdict panel, since DR-083 removed Validate
  from `craft` and `forge`): run the real app from scratch copies of base and branch
  (`git archive … | tar -x`) with the smallest change that reaches it, the same change on both
  sides (there: `Validate` put back into `CRAFT_STAGES`, as before DR-083). Never commit that
  change, and say in the PR exactly what was changed in the scratch copies and why.
- Replace the user's name and long paths before rendering (`…/`).
- Annotate with `~/autose-research/tools/render_annotated.py SPEC.json OUT.png`. Number each box
  and explain it in the legend. **Blue** marks what is the same on both sides, so the reader
  can line them up; **red** marks the problem (before); **green** marks the fix (after).
- When the app is closed: quit the TUI first, then kill tmux and the fake server, by PID. Then
  check `ps -u $USER` for anything left. Never use `until`/`while`/`sleep` polling loops.

## Uploading images

`~/.local/bin/gh pr edit N --body-file F --attach /abs/a.png --attach /abs/b.png`, with
`![alt](/abs/a.png)` in the body. It uploads the files and rewrites the paths. Then save the
live body back (`gh pr view N --json body -q .body > F`), check that no `/home/…` path is left,
and check that each image URL answers 200 without a token. Alt text says what the image shows.
GitHub's signed image URLs expire about five minutes after a page loads; a stale tab shows
broken images until it is refreshed.

## Decision Records, claims and the model

- Put any DR amendment in the same PR: `**Amended (YYYY-MM-DD, #N):** …`, and add a line to its
  Scope.
- Every new or changed DR sentence that can be checked gets a claim in `spec/claims/DR-NNN.toml`
  (verbatim quote) and a Lean theorem tagged `@[dr_claim "DR-NNN.cK"]`, or a refutation and an
  issue. See the `model-python-in-lean` skill.
- A fixed finding, in Lean: delete the `@[dr_refutes "DR-NNN.cK" N]` witness (or turn it into an
  untagged example showing the input now behaves) and prove the claim with
  `@[dr_claim "DR-NNN.cK"]`. While a refutation stays tagged, `trace.py` still counts the claim
  as refuted.
- A fixed finding, in the tests: remove the strict-xfail decorator so the repro becomes an
  ordinary regression test. In `tests/model/test_findings.py` that is `@finding("#N")`; in the
  per-area files `tests/model/test_findings_<area>.py` it is the file's own decorator, numbered
  within the file: `@finding(<n>)` in most, `@providers_finding(<n>)` in the providers file. The
  `REPORTS` entry for `<n>` stays as the record of where it was filed. Set the
  test's docstring to "CLAIM, fixed by nitheesh-me/autose#N — `<theorem>`".
- Run `python3 scripts/trace.py` and `--check`, and commit the regenerated coverage.

## The independent review loop

This loop is for PRs that change code or behaviour. Documentation, skill or process-rule edits
do not need a review agent: commit them directly to `verified-se`.


1. Start one review agent for the PR, independent of the agent that wrote the fix. Give it the PR
   number, the issue, the files, and what to check, but not your conclusions. For later rounds,
   send the same reviewer the fixes as a follow-up instead of starting a new one: it already has
   the context. Start a fresh one only if the PR changed direction.
2. The brief says: read only (no push, comment or edit); remove any scratch worktree it makes;
   **no `until`/`while`/`sleep` polling loops**; run commands in the foreground; report exactly
   "check OK", or numbered findings with file:line, a concrete scenario and a severity.
3. Check each finding yourself, fix it (code, tests, DR, description), push, and start the next
   round. A trade-off that would widen the PR becomes a linked issue and is stated in
   "Conflicts found".
4. When a round says "check OK", post a comment with a table of every round (what it found,
   what was done), and tick the checklist item.

## After the merge

Then: close the fixed issues with a comment; after a batch of merges, rebuild the
security overlay on the new `verified-se`; add claims and Lean for any new DRs; refresh the
research archive with `~/autose-research/backup.sh`.
