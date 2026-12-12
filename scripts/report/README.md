# The verified-SE report

Static HTML pages for the three questions the Lean model answers about AutoSE:

- **Coverage**: Decision Records, their claims, and the Lean theorems that prove or refute them.
- **Correspondence**: which Python functions the model mirrors, and the branches, exception
  paths and state fields the differential tests reach.
- **Correlation**: how DRs, claims, functions, Lean declarations, tests, issues and PRs link, and
  where links are missing.

```sh
python3 scripts/report.py --out build/report --open
```

Open `build/report/index.html` straight from disk: no server, and nothing is fetched from the
network. `build/` is git-ignored; the pages are never committed.

## What it reads

It reads what `scripts/trace.py` and `scripts/correspondence.py` already wrote, and never
recomputes it:

- `spec/coverage.json`, `spec/correspondence.json` (with the strict gate's `strict` section, when
  present), `spec/claims/*.toml`, `docs/DecisionRecords/*.md`, `spec/SCOPE.md`,
  `spec/scope/functions.toml`;
- `spec/AutoSEModel/**/*.lean` for theorem statements, docstrings and line numbers;
- `src/**/*.py` for the source shown on function pages, and `tests/**` for the claim ids, issue
  numbers and `@mirrors` targets of each test;
- `git log` (merge commits name a PR's branch) and `gh issue list` / `gh pr list` for
  `nitheesh-me/autose`, cached in `build/report-cache/github.json` for 12 hours
  (`--refresh-github` refetches, `--offline` never calls `gh`);
- a coverage.py data file of the differential tests, for the per-line marks on function pages.
  The default is `build/report-cache/.coverage`. `--coverage-data FILE` reads another one (a file
  recorded in another worktree maps by its `src/...` path). To make one:

  ```sh
  cd spec && lake build && cd ..
  heavy uv run --no-project --with coverage --with hypothesis --with pytest --with pyyaml \
    --with rich python3 scripts/report.py --run-coverage
  ```

Missing inputs are tolerated: the About page lists which were read.

## Pages

| Page | What it shows |
|---|---|
| `index.html` | Stat tiles with the change since the previous run and a trend line; the weakest modules, DRs and mirrors |
| `dr/index.html`, `dr/<DR>.html` | One row per DR with its settled bar; per claim: quote, kind, status, theorem with its statement and GitHub link, Python functions, tests, issues and PRs; flags |
| `corr/index.html` | Totals, the strict gate's split of `src/`, a heatmap of modules by branch coverage, dead-code candidates, unmirrored modules |
| `mod/<module>.html` | Functions (mirrored, tested, branches, lines, `raise`/`except` arms, claims), classes against Lean structures, orphans, strict-gate gaps |
| `fn/<function>.html` | The Python source, each line marked hit, partial (with the branch never taken), missed or out of scope, beside its Lean mirror |
| `links/index.html` | Graph (cytoscape.js) of the links around one node; a side list carries the same links for keyboard and screen readers |
| `links/matrix.html` | DR x module: claims per pair, shaded by the branch coverage of the functions they name |
| `links/missing.html` | Claims that read like a function no claim names; functions with no claim; functions a differential test runs but no mirror names |
| `scope.html` | Out-of-scope claims by SCOPE.md group, and out-of-scope functions with their reasons |

Press `/` on any page to search claims, functions, theorems, DRs and modules (MiniSearch, in
the page).

## History

Each run appends its headline numbers to `build/report-cache/history.json` (one entry per
commit; a rerun replaces its own). The first run seeds it from the `spec/coverage.json` and
`spec/correspondence.json` committed at recent commits. `--no-history` leaves it alone.

## Local models (optional)

`--models` calls two Ollama models, and caches every answer by the hash of its input in
`build/report-cache/models.json`:

- `embeddinggemma-2` embeds claim quotes and function names and docstrings. Added to TF-IDF it
  finds the function a claim names among 1,349 more often (top 10: 67% against 59% with TF-IDF
  alone), so the missing-links page ranks with both. It also finds claims of other DRs that read
  alike.
- `d3` rates each suggested claim-to-function link (probability that the function implements the
  rule). On known links against hard decoys its ranking is right 76% of the time (AUC 0.76).
  It was also tried for suggesting a claim's kind and got 63%, which is not shown.

Without `--models` (the default, and what CI uses) no model is called; cached answers are still
used, and similarity falls back to TF-IDF. Model output is only ever labelled a suggestion.

## Code

`scripts/report/`: `inputs.py` (readers), `covdata.py` (coverage.py data), `assemble.py` (the
one JSON model; link resolution, branch marks, history, missing links), `models.py`,
`highlight.py` (Python and Lean tokenizers), `html.py` and `render.py` (pages), `cli.py`,
`static/` (CSS and JS), `vendor/` (pinned cytoscape.js 3.35.1 and MiniSearch 7.2.0; licences in
`vendor/NOTICE`). The theme's custom properties and fonts are copied at build time from
`src/gui/static/`. Tests: `tests/test_report.py`. Every run checks the output for broken links
and exits 1 if it finds one.
