# Web cluster: findings

Lean: `spec/AutoSEModel/Web/` (`Fetch`, `FetchClaims` for DR-023; `Labels` for the open clause
of DR-063.c6). No real network was used: `socket.getaddrinfo` and
`socket.create_connection` were replaced by fakes, and urllib's own redirect handling ran on top
of them. The repro script was run with `python3 -B`; the output shown is what it printed.

## Results

| Claim | Result | Lean |
| --- | --- | --- |
| DR-023.c1 | proved | `AutoSE.Web.Fetch.refuse_none_iff` |
| DR-023.c2 | proved | `AutoSE.Web.Fetch.every_hop_checked` |
| DR-023.c3 | proved | `AutoSE.Web.Fetch.failing_location_raised` |
| DR-023.c4 | proved | `AutoSE.Web.Fetch.both_tools_translate` (+ source fact test) |
| DR-063.c6 | proved | `AutoSE.Web.Labels.follow_ups_bounded_clean` |

How DR-023 is modelled. DNS answers and the host urllib connects to are oracles, the redirect
chain is a list of hops, and the trace records each check and each connection. Claims c1-c4
are proved as stated.

## DR-063.c6: "no decision-record number on a label"

Proved for every string (ASCII model). `_without_record_numbers` leaves no `\bDR-\d+` match:
the replacement holds no `D` and ends in a word character, and a kept `D` is followed either by
what was there or by a `t`. `_shorten` makes none: whitespace never sits inside a match and
always counts as a non-word character before one, and cutting keeps a prefix before adding `…`.
`test_label_has_no_record_number` checks the same property on full Unicode text with Hypothesis.

## Out-of-scope reclassifications

None. (DR-023.c5 was already out of scope.)

## Existing mirrors

No problems found in `AutoSE.Session.FollowUps` (imported, unchanged).
