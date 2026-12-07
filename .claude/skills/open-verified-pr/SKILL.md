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
- Never merge without the person's explicit go-ahead.

## Description: sections in this order

First line: `Fixes #N · base verified-se · <how big the Python change is, across which files>`.
A PR with no issue says what it is instead (`Docs only · base verified-se · …`).

1. **Summary**: what a user hit and what now happens instead, in plain words.
2. **What the DR says, and what the code did and now does**: the DR-vs-code figure (below).
   If no code or Decision Record changes, write "Not applicable" and one line saying why.
3. **UI differences**: annotated before/after screenshots of the real app (below). If nothing
   is visible in any UI, write "Not applicable" and one line saying why.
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
11. **Checklist**.

Optional, where they help: a "What a user saw" figure after Summary (a timeline, or a table of
failures), and "Risk and rollback" before the checklist. Older PRs (#62 to #78) used "Review
guide" and "Risk and rollback" in place of "Files to review" and "Conflicts found"; #80 is the
model for this order. The last item, "Independent review agent says check OK", stays unticked
    until it does.

No Mermaid. Tables for comparisons; diagrams only where they show what a table cannot.
Every number and every statement must be true against the code; the review checks them.

## The DR-vs-code figure

Every PR that changes code or a Decision Record has one, placed right after the Summary. It shows what the Decision Records require
and what the code did with a concrete input, before and after the PR.

- Template: `~/autose-research/tools/drflow.typ`; example `drflow-example.typ` next to it.
  Typst only imports from the figure's own folder, so **copy `drflow.typ` next to the figure**
  and start it with `#import "drflow.typ": drflow`.
  `drflow(title:, sub:, claims: ((id, quote), …), cases: ((input, (kind, before), (kind, after)), …), note:)`,
  with `kind` one of `bad` (red), `good` (green), `same` (grey).
- Copy each quote **verbatim** from `spec/claims/*.toml` (the template renders its Markdown).
- Each case is a concrete input. Include at least one unchanged case.
- Write `\#N` for an issue number inside a content block, or Typst reads it as code.
- For a change that is about *which* things are kept, sent or ordered, a row of boxes per
  version can say more (see `~/autose-upload/pr-10/fit-flow.typ`).
- Keep the source and the PNG in `~/autose-upload/pr-<issue>/`, named by the issue the PR fixes
  (as `pr-10/` for #10). Render with `typst compile X.typ X.png --ppi 170` there (the snap `typst`
  cannot use `/tmp`), then **open the PNG and look at it** before uploading.

## Screenshots: the real app, annotated

Screenshots show the running app, never a mock-up.

- **TUI**: run it in tmux against a small fake model server, with an isolated
  `HOME`/`XDG_*` and `AUTOSE_PROVIDER`, `AUTOSE_BASE_URL`, `AUTOSE_MODEL`, `AUTOSE_API_KEY`
  (and `AUTOSE_CONTEXT_LIMIT` when it matters). Before = a worktree of `verified-se`; after =
  the branch. Same server, same prompts. Examples: `~/autose-research/tools/fake_model_server.py`
  and `run_tui_capture.sh`. Capture with `tmux capture-pane -e -J -p -S -200`.
- **Web dashboard**: a browser screenshot of `autose --web`, driven the same way.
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
  (verbatim quote) and a Lean theorem tagged `@[dr_claim "DR-NNN.cK"]`, or a refutation and an issue. A
  fixed finding: remove the `@finding("#N")` pytest decorator from its test in
  `tests/model/test_findings*.py`, and set its docstring to "CLAIM, fixed by nitheesh-me/autose#N — `<theorem>`".
  See the `model-python-in-lean` skill.
- Run `python3 scripts/trace.py` and `--check`, and commit the regenerated coverage.

## The independent review loop

1. Start a **fresh** review agent for each round. Give it the PR number, the issue, the files,
   and what to check. Do not give it your conclusions.
2. The brief says: read only (no push, comment or edit); remove any scratch worktree it makes;
   **no `until`/`while`/`sleep` polling loops**; run commands in the foreground; report exactly
   "check OK", or numbered findings with file:line, a concrete scenario and a severity.
3. Check each finding yourself, fix it (code, tests, DR, description), push, and start the next
   round. A trade-off that would widen the PR becomes a linked issue and is stated in
   "Conflicts found".
4. When a round says "check OK", post a comment with a table of every round (what it found,
   what was done), and tick the checklist item.

## After the merge

Only when the person says so. Then: close the fixed issues with a comment; rebuild the
security overlay on the new `verified-se`; add claims and Lean for any new DRs; refresh the
research archive with `~/autose-research/backup.sh`.
