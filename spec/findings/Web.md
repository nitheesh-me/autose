# Web cluster: findings

Lean: `spec/AutoSEModel/Web/` (`Fetch`, `FetchClaims` for DR-023; `Labels` for the open clause
of DR-063.c6). Repros: `tests/model/test_findings_web.py` (strict xfail, reason
`model finding, Web-<n>`, until fixed; Web-1's are ordinary regression tests since the fix). No real network was used: `socket.getaddrinfo` and
`socket.create_connection` were replaced by fakes, and urllib's own redirect handling ran on top
of them. The repro script was run with `python3 -B`; the output shown is what it printed.

## Results

| Claim | Result | Lean |
| --- | --- | --- |
| DR-023.c1 | proved | `AutoSE.Web.Fetch.refuse_none_iff` |
| DR-023.c2 | proved | `AutoSE.Web.Fetch.every_hop_checked` |
| DR-023.c3 | proved | `AutoSE.Web.Fetch.failing_location_raised` |
| DR-023.c4 | proved | `AutoSE.Web.Fetch.both_tools_translate` (+ source fact test) |
| DR-023.c6 (added) | **refuted**, then proved by the fix (`ghsa-fix`) | `AutoSE.Web.Fetch.public_url_reaches_private_before`; now `public_url_cannot_reach_private` |
| DR-023.c901 (the fix's amendment) | proved | `AutoSE.Web.Fetch.connection_uses_its_own_answer` |
| DR-063.c6 | proved | `AutoSE.Web.Labels.follow_ups_bounded_clean` |

How DR-023 is modelled. DNS is an oracle indexed by *when* it is asked (`dns t host`), because
the guard's lookup and urllib's connect-time lookup are two separate `getaddrinfo` calls. The
host urllib connects to (`connHost`) is an oracle too, since the guard (`_URL_PREFIX` regex) and
urllib (`_splithost` + `unquote` + http.client's port split) parse the URL separately. The
redirect chain is a list of hops. The trace records each `check` (with its result) and each
`connect` (with the address used).

Is any of c1–c4, as written, refuted by the separate lookup or the different parsers? No.
- c1 talks about what `_refuse_non_public_url()` does: it resolves the host it parsed and
  refuses if any resolved address is non-global. That holds. An address that `ipaddress` cannot
  parse is skipped, so it is never counted as non-global.
- c2 says the check runs on every hop. It does: every connection comes straight after a passing
  check of that same URL, and one check licenses one connection (`guarded`).
- c3 says each `Location` is checked before it is followed, and a failing one raises
  `BlockedRedirectError`. Both hold.
- c4 says both tools use the guarded opener and turn the error into a distinct message. Both
  hold.

The gap is between "the check ran" and "the connection went where the check looked". The DR
promises that too, in its Consequences: "A public URL can no longer be used to reach a private
address by redirection". I added that sentence as DR-023.c6 and refuted it below. The model also
proves the positive side (`stable_world_connects_only_global_before`, untagged, on the model
before the fix): with a resolver whose
answers do not change, and urllib connecting to the host the guard parsed, no connection reaches
a non-global address. So the two gaps below are the only way in.

## Web-1: a public URL still reaches a private address by redirection (check/connect split)

- Claim: DR-023.c6 (added), "A public URL can no longer be used to reach a private address by
  redirection" (DR-023, Consequences, Positive). The module docstring makes the same promise:
  "closing the local SSRF path even on an approved call".
- Code: `src/logic/common/tools/web.py:91`. The guard calls `socket.getaddrinfo(host, None)` on
  the host from its regex (`:89`) and then discards the addresses. `:123` does the same for each
  redirect. The connection is made later by urllib (`:160`, `:220`), which parses the URL again
  and calls `getaddrinfo` again in `socket.create_connection`. Nothing ties the connection to
  an address the guard approved.
- Trigger 1 (DNS rebinding): a public page answers `302 Location: http://rebind.test/...`. The
  attacker's name server answers `rebind.test` with TTL 0: a public address to the guard's
  lookup, then `127.0.0.1` to urllib's lookup a moment later. The same works without a
  redirect, on the approved URL itself, but the DR's claim is about redirection.
- Trigger 2 (parser split, with a resolver that never changes its answers): `Location:
  http://a%2epriv.evil.test/x`. The guard resolves the literal name `a%2epriv.evil.test`
  (public). urllib `unquote`s the host and connects to `a.priv.evil.test` (`127.0.0.1`). Whether
  a real system resolver sends a query for a name containing `%` was not tested (no network).
  The fake resolver shows the two lookups are for different names.
- Repro (`/tmp/.../scratchpad/web/r1.py`, fakes as in `tests/model/test_findings_web.py`):
  ```python
  install({'pub.test': ['93.184.216.34'], 'rebind.test': ['93.184.216.35', '127.0.0.1']},
          {'93.184.216.34': redirect('http://rebind.test/latest/meta-data/'),
           '127.0.0.1': page('SECRET-METADATA')})
  print(web.fetch_url('http://pub.test/'), LOG)
  # # http://pub.test/
  # SECRET-METADATA [('lookup', 'pub.test', '93.184.216.34'), ('lookup', 'pub.test', '93.184.216.34'),
  #   ('connect', 'pub.test', '93.184.216.34'), ('lookup', 'rebind.test', '93.184.216.35'),
  #   ('lookup', 'rebind.test', '127.0.0.1'), ('connect', 'rebind.test', '127.0.0.1')]

  install({'pub.test': ['93.184.216.34'], 'a%2epriv.evil.test': ['93.184.216.36'],
           'a.priv.evil.test': ['127.0.0.1']},
          {'93.184.216.34': redirect('http://a%2epriv.evil.test/x'), '127.0.0.1': page('SECRET-PCT')})
  print(web.fetch_url('http://pub.test/'), LOG)
  # # http://pub.test/
  # SECRET-PCT [... ('lookup', 'a%2epriv.evil.test', '93.184.216.36'),
  #   ('lookup', 'a.priv.evil.test', '127.0.0.1'), ('connect', 'a.priv.evil.test', '127.0.0.1')]
  ```
- Lean: `AutoSE.Web.Fetch.public_url_reaches_private` (rebinding, tagged) and
  `AutoSE.Web.Fetch.unquoted_host_reaches_private` (parser split, untagged second witness).
  `rebind_trace` gives the full trace.
- Severity: high. This is the attack the DR exists to stop: SSRF to loopback or cloud metadata
  from an attacker-controlled page, on a call the user approved. It needs only a domain with a
  TTL-0 record, which is a standard, tooled technique.
- Security: yes (network / SSRF guard).
- Fix: resolve once and connect to the checked address. Validate every address from one
  `getaddrinfo` call, then make urllib connect to that exact IP: give the opener a custom
  `HTTPConnection`/`HTTPSConnection` whose `connect()` uses the pre-resolved, checked address,
  and keep `server_hostname`/`Host` as the name. Do this on every hop. Also take the host to
  check from the same parse urllib uses (`urllib.parse.urlsplit(url)`, then `.hostname` after
  `unquote`), or refuse any URL whose host contains `%`, `@` or `\`. This is the "pin" option
  the DR rejected, but applied per hop to the hop's own name. That fits the DR's reasoning: it
  checks the property that matters, on the address actually used.

## Other observations (not DR-023/063 claims; nothing changed)

- `fetch_url("http://pub.test:1@127.0.0.1/")` raises `http.client.InvalidURL: nonnumeric port:
  '1@127.0.0.1'` out of the tool instead of returning an error string. The guard resolves
  `pub.test` (its regex stops at `:`), urllib keeps the userinfo in the host, and `do_open`
  builds the connection outside its `try`. It is not a bypass, because the connection never
  happens, but the exception escapes the handler. Fix: catch `http.client.HTTPException` (or
  `ValueError`) next to `URLError`, or refuse userinfo in the guard.
- The three hosts disagree. For `http://docs.python.org:1@127.0.0.1/`, the guard checks
  `docs.python.org`, `allowances.offer_for` offers "pages on 127.0.0.1"
  (`urlparse(url).hostname`, `src/logic/common/allowances.py:233`), and urllib would connect to
  neither. For `http://a%2epriv.evil.test/` the allowance is "pages on a%2epriv.evil.test" while
  the connection goes to `a.priv.evil.test`. Low on its own, since the allowance names the
  attacker's own domain, but one shared host parser would remove the whole class (DR-048 is not
  in this cluster).
- urllib refuses a redirect to a scheme other than http/https/ftp *before* calling
  `redirect_request` (HTTP error, not `BlockedRedirectError`). The model treats a `Location` as
  already accepted by urllib. An `ftp://` `Location` reaches the guard and is refused with "only
  absolute http:// or https:// URLs are supported", inside the "redirected to a non-public
  address" message. That wording is misleading but safe.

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
