---
name: file-verified-issue
description: Use when filing a GitHub issue (or discussion) for a divergence the Lean model of AutoSE found, or updating one. Covers the issue template, the figure, labels, linking the issue number back into Lean and tests, and which repositories are off limits.
---

# Filing a model finding

## Where

- **Only** `nitheesh-me/autose`: issues, discussions, and draft PRs from `verified-se`.
- **Never** autose.dev, the `AutoSE-Labs/autose` repo, or the `gh-pages` branch.
- Everything must be reviewable by a person: one finding per issue, short, with a reproduction.
- Security-relevant findings (approval gate, allowances, path confinement, network checks) are
  **not** filed publicly until the user says how to disclose them.
- Commits carry no `Co-Authored-By` trailer.

## Before filing

1. A Lean witness exists and is tagged `@[dr_refutes "<claim>"]`.
2. The same input reproduces in Python. Write it as a strict-xfail test in
   `tests/model/test_findings.py`.
3. A figure exists. Copy any `spec/figures/issues/<name>.typ`: it uses `lanes(...)` from
   `_style.typ`, which shows the input, what the DR says, and what the code does. Render it:
   `typst compile --root ../.. <name>.typ <name>.png --ppi 200`. The snap `typst` cannot write
   to `/tmp`.
4. Commit and push `verified-se`, so permalinks and raw image URLs resolve.

## Body (sections in this order)

1. **What the claim says**: each claim quoted, with its ID.
2. **What the code does**: a permalink at the `main` commit that was modelled, and one
   paragraph.
3. The figure, as a raw.githubusercontent URL at the `verified-se` commit.
4. **Reproduce**: a few lines of Python.
5. **How it was found**: the Lean theorem permalink, plus the regression test link.
6. **Possible fix**: one or two sentences.

Labels: `verified-se`, plus `model-divergence` or `spec-conflict`, plus `severity:{high,med,low}`.

## After filing

- Add the number to the Lean tag: `@[dr_refutes "DR-NNN.cK" <n>]`.
- Change the test marker to `@finding("#<n>")`.
- Rebuild, then run `python scripts/trace.py --check` (it fails on an unfiled refutation).
