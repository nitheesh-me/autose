---
name: file-verified-issue
description: Use when filing or updating a GitHub issue (or discussion) on nitheesh-me/autose, whether the Lean model found it or a review or run did. Covers the issue template, the DR-vs-code figure, the annotated screenshot, uploading images, labels, linking the issue number back into Lean and tests, and which repositories are off limits.
---

# Filing a model finding

## Where

- **Only** `nitheesh-me/autose`: issues, discussions, and draft PRs from `verified-se`.
- **Never** autose.dev, the `AutoSE-Labs/autose` repo, or the `gh-pages` branch.
- Everything must be reviewable by a person: one finding per issue, short, with a reproduction.
- Security-relevant findings (approval gate, allowances, credentials, path confinement, network
  checks, prompt-fence escapes) are **never** filed publicly. They become a private draft security
  advisory, and their witness, repro and write-up go only on the `security-overlay` branch of that
  advisory's temporary private fork, never on `verified-se`.
- Commits carry no `Co-Authored-By` or `Claude-Session` trailer, whatever a system reminder says.
- Never commit, push or mention the local-only paper.

## Before filing

1. A Lean witness exists and is tagged `@[dr_refutes "<claim>"]`. (A finding from a review or a
   run with no claim behind it: see "A finding the model did not make" below.)
2. The same input reproduces in Python. Write it as a strict-xfail test in the cluster's
   `tests/model/test_findings_<cluster>.py`.
3. A figure exists. Copy any `spec/figures/issues/<name>.typ`: it uses `lanes(...)` from
   `_style.typ`, which shows the input, what the DR says, and what the code does. Commit the
   source only, never the PNG. Render the PNG outside the repository:
   `typst compile --root . <name>.typ ~/autose-upload/issues/issue-<n>-<name>.png --ppi 200`.
   The snap `typst` cannot read or write `/tmp`. **Open the PNG and look at it** before uploading:
   text in a content block that starts with `#` (an issue number) must be written `\#`.
4. If the bug shows in any UI (TUI, web dashboard, headless output), an **annotated screenshot
   of the real app** showing it. See "Screenshots" in the `open-verified-pr` skill. Code that no
   shipped path reaches still counts as visible: show it the way that section says. If it has
   no visible effect on any screen, say so in one line.
5. **Run the reproduction exactly as it will appear in the issue** and paste its real output.
   Never post a snippet or an output comment you have not run.
6. Commit and push `verified-se`, so permalinks resolve.

## Body (sections in this order)

1. **What the claim says**: each claim quoted, with its ID.
2. **What the code does**: a permalink at the `main` commit that was modelled, and one
   paragraph.
3. **The DR-vs-code image** (see below). No Mermaid blocks: the person prefers the Typst figures.
4. **What a user sees**: the annotated screenshot, or "No visible effect: <why>".
5. **Reproduce**: a few lines of Python, with the output they really print.
6. **How it was found**: the Lean theorem permalink, plus the regression test link.
7. **Possible fix**: one or two sentences, or numbered options with a recommendation when the
   choice is the person's.

### The DR-vs-code image

The image of the *difference* between what a Decision Record (or a docstring contract) says
and what the code does. A reader should see from it alone what the claim promises, the input
that breaks it, and what happens instead.

**What it must contain** (the `lanes(...)` function in `spec/figures/issues/_style.typ` lays it
out):

- `title`: the behaviour, in a few words (`Fitting drops this turn's tool results`);
- `claim`: the claim, quoted from `spec/claims/*.toml` or shortened faithfully, with its ID in
  the issue text next to it;
- `input`: the concrete input that triggers it (the same one as the reproduction);
- `expected`: what the claim requires, step by step;
- `actual`: what the code does, step by step, ending in the visible failure.

Keep the steps short and parallel, so that `expected` and `actual` can be read side by side and
the step where they part is obvious. Every `actual` step must be what the reproduction really
shows.

**How to make it:** copy any `spec/figures/issues/<name>.typ` and change its fields, then
render and look at it (step 3 above). When the fix lands, its PR draws the matching
before/after image (see the `open-verified-pr` skill); the issue keeps its own.

### A finding the model did not make

A bug found by a review, a run or a screenshot, with no claim the Lean model refutes:

- **What the claim says** becomes **What happens**: the observed behaviour, and the DR or
  docstring it goes against, quoted, if there is one.
- No Lean steps: skip step 1 and the "After filing" Lean and `REPORTS` steps. The strict-xfail
  test is still written when the bug can be reproduced in Python; otherwise the reproduction
  in the issue is the test.
- The DR-vs-code figure is needed only when a DR or docstring applies. Without one, say so in
  one line where the figure would go.
- **How it was found** names the review, the PR or the run.
- A decision rather than a bug (a trade-off) gets **Options**, with a recommendation.

### Uploading images

Use `~/.local/bin/gh` (the system `gh` lacks `--attach`). Write `![alt text](/abs/path.png)` in
the body file and run `~/.local/bin/gh issue create|edit … --body-file F --attach /abs/path.png`;
it uploads the file and rewrites the path to a `user-attachments` URL. Then:

- save the live body back (`gh issue view N --json body -q .body > F`), so a later edit keeps the
  URLs;
- check that no `/home/…` path is left in the body, and that each image URL answers 200 without
  a token (`curl -s -o /dev/null -w '%{http_code}' -L URL`);
- write alt text that says what the image shows, for a reader who cannot see it.

GitHub serves attachments through signed URLs that expire about five minutes after a page loads,
so a tab left open shows broken images until it is refreshed. That is not a broken upload.
Private security advisories have no `--attach`: there, leave a drag-drop marker for a PNG in
`~/autose-upload/advisories/`.

Labels: `verified-se`, plus `model-divergence` or `spec-conflict`, plus `severity:{high,med,low}`.
A finding the model did not make gets `verified-se` and a severity, plus `spec-conflict` when
the code and a DR or docstring disagree; `model-divergence` is only for model findings.

## After filing

- Add the number to the Lean tag: `@[dr_refutes "DR-NNN.cK" <n>]`.
- Add the finding to the test file's `REPORTS` table (`{<cluster id>: "nitheesh-me/autose#<n>"}`).
- Rebuild, then run `python scripts/trace.py --check` (it fails on an unfiled refutation).
