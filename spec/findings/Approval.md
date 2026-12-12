# Approval cluster: findings

DRs: DR-012, DR-044, DR-048, DR-050, DR-052, DR-053, DR-057. Model:
`spec/AutoSEModel/Approval/` (Shell, Offer, OfferClaims, Rules, Gate, GateClaims, Bridge,
BridgeClaims, Tui, Saved, Config, Facts). Repro tests: `tests/model/test_findings_approval.py`.
Already-reported findings (`!`/`coproc`, sibling subcommands, overwriting commands, `cd&&`,
model arguments overriding caps) are not repeated here.

## Out-of-scope reclassifications

- DR-044.c3 — superseded by DR-048: a session yes covers calls like the one answered (same
  command words, host), not the whole tool (DR-048 is titled "… Not the Whole Tool").
- DR-044.c5 — superseded by DR-057: allowances are saved with the session and can be
  workspace-wide; the per-session part, revoke and scope are DR-048.c10 and DR-057.c8.
- DR-044.c7 — superseded by DR-057 ("A session's own rules are saved with it"); DR-057.c1/c2.
- DR-050.c6 — the same sentence, superseded by DR-057.
- DR-050.c2 — superseded in part by DR-052 (`;`/`&&` chains are now split and judged part by
  part; `pytest && ls` is offered). The still-valid parts are registered as new claims
  DR-050.c7 (`sort`/`uniq`/`tee` are not filters) and DR-050.c8 (a pipe into anything else, a
  redirect into a file), both proved; `$(…)`/backticks are DR-052.c6.

## Notes on the model and on existing mirrors

- 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): DR-048 is amended so a standing yes
  covers the exact command it was given for, and a command the shell expands something in is
  only once. The derivation and its mirrors (`_pattern_from`, `_split_chain`,
  `_without_output_shaping`, `shlex.split`) are gone with the Python they mirrored; the claims
  about them (DR-048.c2-c5, DR-050.c1/c3/c4/c7/c8, DR-052.c1-c6, DR-057.c5, DR-062.c10/c11) are
  out of scope as superseded, and DR-048.c11-c14 and DR-057.c10 are proved in their place. The
  `pytest | cat ~/.ssh/id_rsa` observation below no longer applies: that text is covered only by
  an allowance for itself (and `~` makes it once-only).
- `AutoSE.Allowance.interpreter` (existing, `Allowance.lean`) uses `String.drop`, which the
  kernel does not reduce, so `decide +kernel` cannot evaluate any witness whose program starts
  with `python`/`pypy`. The witnesses here use `node` instead; the differential tests do cover
  `python`. A `List Char` version of `interpreter` would fix it.
- The new character-level mirrors (`_split_chain`, `_without_output_shaping`, `shlex.split`,
  `background_form`, `offer_for`, `allowance_for_rule`, `recheck_rule`, `standing_for`) agree
  with Python on 180,000 random shell-ish strings besides the Hypothesis tests.
- The bridge state machine (`Bridge.lean`) has no differential test (it needs threads and a
  session); its claims are proved for every state where they are maps over the desk, and on
  concrete desks for the "answers what is waiting" liveness claims (DR-048.c8, DR-050.c5,
  DR-057.c1, DR-057.c8).
- Observation, not a DR divergence: a filter's file arguments are trusted (`pytest | cat
  ~/.ssh/id_rsa` runs under a `pytest` allowance and sends the file to the model). DR-050 says
  "a filter that only reads", which this is; DR-050's own Negative section accepts it.
