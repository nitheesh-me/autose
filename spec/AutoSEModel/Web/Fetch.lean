/-
The non-public address check and its redirect guard (DR-023): `_refuse_non_public_url`,
`_GuardedRedirectHandler.redirect_request`, `_guarded_opener`, `fetch_url` and `web_search`
(`src/logic/common/tools/web.py`).

Abstractions.
* Text is ASCII. `url.strip()` strips the ASCII characters `str.isspace` accepts; `re.IGNORECASE`
  is ASCII case folding (Python's also lets `ſ` match `s`, which only widens what is refused).
* An address is what `getaddrinfo` returned: whether `ipaddress.ip_address` parses it and, if so,
  whether it `is_global`. `name` only tells witnesses apart.
* DNS is an oracle indexed by *when* it is asked: `dns t host` is the answer to the `t`-th lookup
  of the whole fetch (`none` for `gaierror`). The check's lookup and urllib's connect-time lookup
  are separate calls, so they are separate indices. A world whose answers do not depend on `t`
  is a stable resolver.
* urllib is an oracle where AutoSE does not decide: `connHost url` is the host `http.client`
  connects to (urllib's `_splithost` + `unquote`, then the port split), `serve addr url` what the
  server at that address answers, a redirect's `Location` already made absolute by urllib
  (`urljoin`), and already past urllib's own scheme filter (http/https/ftp/relative).
  `socket.create_connection` connects to the first address it is given.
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

/-- Opening `url` with `_guarded_opener()`: connect (one lookup at `t`), and on a redirect run
`redirect_request` (one lookup at `t + 1`) before urllib's loop check and the next hop.
`visited` is urllib's `redirect_dict`, as a list with repeats. -/
@[py_mirror "logic.common.tools.web._guarded_opener"]
def openChain (w : World) : Nat → Nat → List (List Char) → List Char → Except Raised Unit × List Ev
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
              let r := openChain w f (t + 2) (loc :: visited) next
              (r.1, .connect url a :: .check loc true :: r.2)

inductive Out
  | refused (r : Refusal)
  | blocked (r : Refusal)
  | httpError (code : Nat)
  | unreachable
  | page
  | emptyQuery
  deriving DecidableEq, Repr

/-- The `except` clauses in order: `BlockedRedirectError` (an `HTTPError` with code 403) first,
then `HTTPError`, then `URLError`/`TimeoutError`. -/
def handle : Except Raised Unit → Out
  | .ok () => .page
  | .error (.blockedRedirect _ r) => .blocked r
  | .error (.httpError c) => .httpError c
  | .error .urlError => .unreachable

/-- Check, then open with the guarded opener: the body `fetch_url` and `web_search` share. -/
def checkedOpen (w : World) (url : List Char) : Out × List Ev :=
  match refuse (w.dns 0) url with
  | some r => (.refused r, [.check url false])
  | none =>
    let r := openChain w chainFuel 1 [] url
    (handle r.1, .check url true :: r.2)

@[py_mirror "logic.common.tools.web.fetch_url"]
def fetchUrl (w : World) (url : List Char) : Out × List Ev := checkedOpen w url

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
def openerHandlers : List String := ["_GuardedRedirectHandler"]

end AutoSE.Web.Fetch
