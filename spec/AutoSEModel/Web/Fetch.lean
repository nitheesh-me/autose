/-
The non-public address check and its redirect guard (DR-023): `_refuse_non_public_url`,
`_GuardedRedirectHandler.redirect_request`, `_guarded_opener`, `fetch_url` and `web_search`
(`src/logic/common/tools/web.py`).

Abstractions.
* Text is ASCII. `url.strip()` strips the ASCII characters `str.isspace` accepts; `re.IGNORECASE`
  is ASCII case folding (Python's also lets `ſ` match `s`, which only widens what is refused).
* An address is what `getaddrinfo` returned: whether `ipaddress.ip_address` parses it and, if so,
  whether it is public (`_is_public`: `is_global`, and for an IPv6 address that wraps an IPv4 one
  (NAT64 `64:ff9b::/96`, IPv4-mapped, SIIT `::ffff:0:0/96`, IPv4-compatible `::/96`) the IPv4
  address is global too; the field keeps its name `isGlobal`). `name` only tells witnesses apart.
* DNS is an oracle indexed by *when* it is asked: `dns t host` is the answer to the `t`-th lookup
  of the whole fetch (`none` for `gaierror`). The check's lookup and the connection's lookup
  are separate calls, so they are separate indices. A world whose answers do not depend on `t`
  is a stable resolver.
* Since GHSA-p87p-2c7r-f56j the opener's connections are `_CheckedHTTPConnection`s: the
  connection resolves the host it connects to once (`_public_addresses`), refuses if any address
  that parses is not global, and tries the addresses that parse, in order, connecting to IP
  literals only (`_connect_checked`), so nothing is looked up again. The model before that fix
  is kept as `openChainBefore` and `fetchUrlBefore`, for the witnesses it refutes. Requests sent
  through a proxy the user configured (`http_proxy`, `https_proxy`) are not modelled: they go to
  the proxy, which resolves the host, so every result below is for a fetch with no proxy.
* urllib is an oracle where AutoSE does not decide: `connHost url` is the host `http.client`
  connects to (urllib's `_splithost` + `unquote`, then the port split), `serve addr url` what the
  server at that address answers, a redirect's `Location` already made absolute by urllib
  (`urljoin`), and already past urllib's own scheme filter (http/https/ftp/relative).
  Before the fix, `socket.create_connection` connected to the first address it was given.
* urllib's loop limits are mirrored (`max_repeats` 4, `max_redirections` 10, checked after
  `redirect_request`, raising the redirect's HTTP error), with fuel on top for termination.
-/
import AutoSEModel.Trace

namespace AutoSE.Web.Fetch

structure Addr where
  name : Nat
  parses : Bool
  isGlobal : Bool
  deriving DecidableEq, Repr, Inhabited

/-- `str.isspace` on ASCII. -/
def isSpace (c : Char) : Bool :=
  c == ' ' || (9 ≤ c.toNat && c.toNat ≤ 13) || (0x1c ≤ c.toNat && c.toNat ≤ 0x1f)

def stripS (s : List Char) : List Char :=
  ((s.dropWhile isSpace).reverse.dropWhile isSpace).reverse

/-- What follows `(https?)://` at the start, case-insensitively. -/
def afterScheme : List Char → Option (List Char)
  | a :: b :: c :: d :: rest =>
    if [a, b, c, d].map Char.toLower == "http".toList then
      match rest with
      | ':' :: '/' :: '/' :: r => some r
      | x :: ':' :: '/' :: '/' :: r => if x.toLower == 's' then some r else none
      | _ => none
    else none
  | _ => none

def hostStop : List Char := "/:?#".toList

/-- `_URL_PREFIX.match(url.strip())` and its group 2: `[^/:?#]+` after the scheme. -/
def hostOf (url : List Char) : Option String :=
  (afterScheme (stripS url)).bind fun r =>
    let h := r.takeWhile (fun c => !hostStop.contains c)
    if h.isEmpty then none else some (String.ofList h)

inductive Refusal
  | notHttp
  | unresolved (host : String)
  | nonPublic (host : String)
  deriving DecidableEq, Repr

/-- `_refuse_non_public_url(url)`, `resolve` being `getaddrinfo` at that moment. An address
`ipaddress` cannot parse is skipped (`continue`). -/
@[py_mirror "logic.common.tools.web._refuse_non_public_url"]
def refuse (resolve : String → Option (List Addr)) (url : List Char) : Option Refusal :=
  match hostOf url with
  | none => some .notHttp
  | some h =>
    match resolve h with
    | none => some (.unresolved h)
    | some addrs => if addrs.any (fun a => a.parses && !a.isGlobal) then some (.nonPublic h)
      else none

inductive Resp
  | page
  | redirect (loc : List Char)
  | status (code : Nat)
  | down
  deriving DecidableEq, Repr

structure World where
  dns : Nat → String → Option (List Addr)
  connHost : List Char → String
  serve : Addr → List Char → Resp

inductive Ev
  | check (url : List Char) (passed : Bool)
  | connect (url : List Char) (addr : Addr)
  deriving DecidableEq, Repr

inductive Raised
  | blockedRedirect (url : List Char) (r : Refusal)
  | httpError (code : Nat)
  | urlError
  /-- `URLError` whose reason is a `NonPublicAddressError`: a checked connection refused. -/
  | connectRefused (r : Refusal)
  deriving DecidableEq, Repr

/-- `_GuardedRedirectHandler.redirect_request`: refuse, or let urllib build the next request. -/
@[py_mirror "logic.common.tools.web._GuardedRedirectHandler.redirect_request"]
def redirectRequest (resolve : String → Option (List Addr)) (newurl : List Char) :
    Except Raised (List Char) :=
  match refuse resolve newurl with
  | some r => .error (.blockedRedirect newurl r)
  | none => .ok newurl

def maxRepeats : Nat := 4
def maxRedirections : Nat := 10
/-- Enough fuel for urllib's own limits to stop every chain first (4 × 10). -/
def chainFuel : Nat := 41

/-- Before GHSA-p87p-2c7r-f56j: opening `url` connected to the first address of urllib's own
lookup (at `t`), unchecked, and on a redirect ran `redirect_request` (one lookup at `t + 1`)
before urllib's loop check and the next hop. `visited` is urllib's `redirect_dict`, as a list
with repeats. -/
def openChainBefore (w : World) : Nat → Nat → List (List Char) → List Char → Except Raised Unit × List Ev
  | fuel, t, visited, url =>
    match w.dns t (w.connHost url) with
    | none => (.error .urlError, [])
    | some [] => (.error .urlError, [])
    | some (a :: _) =>
      match w.serve a url with
      | .page => (.ok (), [.connect url a])
      | .down => (.error .urlError, [.connect url a])
      | .status c => (.error (.httpError c), [.connect url a])
      | .redirect loc =>
        match redirectRequest (w.dns (t + 1)) loc with
        | .error e => (.error e, [.connect url a, .check loc false])
        | .ok next =>
          if visited.count loc ≥ maxRepeats || visited.eraseDups.length ≥ maxRedirections then
            (.error (.httpError 302), [.connect url a, .check loc true])
          else
            match fuel with
            | 0 => (.error (.httpError 302), [.connect url a, .check loc true])
            | f + 1 =>
              let r := openChainBefore w f (t + 2) (loc :: visited) next
              (r.1, .connect url a :: .check loc true :: r.2)

/-- `_connect_checked`'s loop: try each checked address in order until one answers. A refused
connection (`down`) moves to the next; the answer of the first that connects is what urllib
reads. -/
def tryAddrs (w : World) (url : List Char) : List Addr → Option Resp × List Ev
  | [] => (none, [])
  | a :: rest =>
    match w.serve a url with
    | .down => let r := tryAddrs w url rest; (r.1, .connect url a :: r.2)
    | resp => (some resp, [.connect url a])

/-- `_public_addresses`: one lookup of the host the connection is for; refused if any address
that parses is not global; else the addresses that parse, in order. -/
@[py_mirror "logic.common.tools.web._public_addresses"]
def publicAddrs (answer : Option (List Addr)) (host : String) : Except Raised (List Addr) :=
  match answer with
  | none => .error .urlError
  | some addrs =>
    if addrs.any (fun a => a.parses && !a.isGlobal) then .error (.connectRefused (.nonPublic host))
    else .ok (addrs.filter (·.parses))

/-- Opening `url` with `_guarded_opener()`: a checked connection (one lookup at `t`, then
`_connect_checked` over the addresses it checked), and on a redirect `redirect_request` (one
lookup at `t + 1`) before urllib's loop check and the next hop. -/
@[py_mirror "logic.common.tools.web._guarded_opener"
  "logic.common.tools.web._connect_checked"]
def openChain (w : World) : Nat → Nat → List (List Char) → List Char → Except Raised Unit × List Ev
  | fuel, t, visited, url =>
    match publicAddrs (w.dns t (w.connHost url)) (w.connHost url) with
    | .error e => (.error e, [])
    | .ok addrs =>
      let tried := tryAddrs w url addrs
      match tried.1 with
      | none => (.error .urlError, tried.2)
      | some .down => (.error .urlError, tried.2)
      | some .page => (.ok (), tried.2)
      | some (.status c) => (.error (.httpError c), tried.2)
      | some (.redirect loc) =>
        match redirectRequest (w.dns (t + 1)) loc with
        | .error e => (.error e, tried.2 ++ [.check loc false])
        | .ok next =>
          if visited.count loc ≥ maxRepeats || visited.eraseDups.length ≥ maxRedirections then
            (.error (.httpError 302), tried.2 ++ [.check loc true])
          else
            match fuel with
            | 0 => (.error (.httpError 302), tried.2 ++ [.check loc true])
            | f + 1 =>
              let r := openChain w f (t + 2) (loc :: visited) next
              (r.1, tried.2 ++ .check loc true :: r.2)

inductive Out
  | refused (r : Refusal)
  | blocked (r : Refusal)
  /-- A checked connection refused (the `URLError` clause, by its reason). -/
  | connectRefused (r : Refusal)
  | httpError (code : Nat)
  | unreachable
  | page
  | emptyQuery
  deriving DecidableEq, Repr

/-- The `except` clauses in order: `BlockedRedirectError` (an `HTTPError` with code 403) first,
then `HTTPError`, then `URLError`/`TimeoutError`, which reports a refused connection
(`_refused_connection`) as such. -/
def handle : Except Raised Unit → Out
  | .ok () => .page
  | .error (.blockedRedirect _ r) => .blocked r
  | .error (.httpError c) => .httpError c
  | .error .urlError => .unreachable
  | .error (.connectRefused r) => .connectRefused r

/-- Check, then open with the guarded opener: the body `fetch_url` and `web_search` share. -/
def checkedOpen (w : World) (url : List Char) : Out × List Ev :=
  match refuse (w.dns 0) url with
  | some r => (.refused r, [.check url false])
  | none =>
    let r := openChain w chainFuel 1 [] url
    (handle r.1, .check url true :: r.2)

/-- `checkedOpen` before GHSA-p87p-2c7r-f56j. -/
def checkedOpenBefore (w : World) (url : List Char) : Out × List Ev :=
  match refuse (w.dns 0) url with
  | some r => (.refused r, [.check url false])
  | none =>
    let r := openChainBefore w chainFuel 1 [] url
    (handle r.1, .check url true :: r.2)

@[py_mirror "logic.common.tools.web.fetch_url"]
def fetchUrl (w : World) (url : List Char) : Out × List Ev := checkedOpen w url

/-- `fetch_url` before GHSA-p87p-2c7r-f56j. -/
def fetchUrlBefore (w : World) (url : List Char) : Out × List Ev := checkedOpenBefore w url

def searchPrefix : List Char := "https://duckduckgo.com/html/?q=".toList

/-- `web_search`; `quoted` is `urllib.parse.quote(query)`. -/
@[py_mirror "logic.common.tools.web.web_search"]
def webSearch (w : World) (query quoted : List Char) : Out × List Ev :=
  if (stripS query).isEmpty then (.emptyQuery, []) else checkedOpen w (searchPrefix ++ quoted)

/-! ### Structure facts, recomputed from the source by `tests/model/test_differential_web.py` -/

/-- For each network tool: the opener it opens with, and its `except` clauses in order. -/
def toolFacts : List (String × String × List String) :=
  [("fetch_url", "_guarded_opener", ["BlockedRedirectError", "HTTPError", "URLError"]),
   ("web_search", "_guarded_opener", ["BlockedRedirectError", "HTTPError", "URLError"])]

/-- The handlers `_guarded_opener` builds its opener with. -/
def openerHandlers : List String :=
  ["_GuardedRedirectHandler", "_CheckedHTTPHandler", "_CheckedHTTPSHandler"]

end AutoSE.Web.Fetch
