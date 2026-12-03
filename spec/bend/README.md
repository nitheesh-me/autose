# Bend2 mirror (comparison only)

Two pieces of the Lean model, rewritten in Bend 2 (`bend` 2.0.40) to compare the tools:

- `tiers.bend`: `ratchet`, with the law `ratchet_up` (DR-003.c3; Lean: `AutoSE.classified_never_lowers`).
- `journal.bend`: `ChangeJournal.record`, with the law `coalesce_hides_edit`, the witness behind
  issue #14 (Lean: `AutoSE.Tools.coalescing_hides_user_edit`).

`LAWS.bend` states the laws; `PROOF.bend` proves them.

```sh
bend PROOF.bend --verdict   # ALL PROOFS CHECK, rechecked by the kernel with a Lean proof
```

No claim in `spec/claims` depends on these files; the Lean model carries every claim.
