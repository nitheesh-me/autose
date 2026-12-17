# Bend2 mirror (comparison only)

Two pieces of the Lean model, rewritten in Bend 2 (`bend` 2.0.40) to compare the tools:

- `tiers.bend`: `ratchet`, with the law `ratchet_up` (DR-003.c3; Lean: `AutoSE.classified_never_lowers`).
- `journal.bend`: `ChangeJournal.record` as it was before issue #14 was fixed, with the law
  `coalesce_hides_edit`, the witness behind that issue. The fixed code is modelled in Lean
  (`AutoSE.Session.Journal.mid_turn_edit_not_overwritten`).

`LAWS.bend` states the laws; `PROOF.bend` proves them.

```sh
bend PROOF.bend --verdict   # ALL PROOFS CHECK, rechecked by the kernel with a Lean proof
```

No claim in `spec/claims` depends on these files; the Lean model carries every claim.
