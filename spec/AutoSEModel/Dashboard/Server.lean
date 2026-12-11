/-
The dashboard's local-trust checks (`src/gui/server.py`, DR-029): `DashboardHandler._authorized`
with `_host_allowed`, `_origin_allowed`, `Dashboard.allowed_hosts` and `_hostname`.

Headers are strings; `Origin` is given as the `netloc` `urlparse` reads from it (`none` when the
header is absent or empty, which `_origin_allowed` treats alike). Whether the bound address is
"every interface" (`_serves_every_interface`, an `ipaddress` question) is an input. The token
comparison is `secrets.compare_digest`, i.e. equality.
-/
import AutoSEModel.Trace

namespace AutoSE.Dashboard.Server

def isWs (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c'

def stripL (cs : List Char) : List Char := (cs.dropWhile isWs).reverse.dropWhile isWs |>.reverse

def lowerC (c : Char) : Char := if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def takeThrough (c : Char) : List Char → Option (List Char)
  | [] => none
  | x :: xs => if x == c then some [x] else (takeThrough c xs).map (x :: ·)

/-- `_hostname`: strip, lower, keep a bracketed IPv6 literal, otherwise cut at the first `:`. -/
@[py_mirror "gui.server._hostname"]
def hostname (netloc : String) : String :=
  let v := (stripL netloc.toList).map lowerC
  match v with
  | '[' :: _ => String.ofList ((takeThrough ']' v).getD v)
  | _ => String.ofList (v.takeWhile (· != ':'))

def loopbackNames : List String := ["localhost", "127.0.0.1", "::1", "[::1]"]

structure Config where
  /-- The address the server is bound to (`Dashboard.host`). -/
  bound : String
  /-- `_serves_every_interface(bound)`. -/
  every : Bool
  token : String
  /-- The port it serves on, for stating what "same origin" means. -/
  port : String
  deriving Repr

@[py_mirror "gui.server.Dashboard.allowed_hosts"]
def allowed (c : Config) : List String :=
  loopbackNames ++ [c.bound] ++ (if c.every then ["*"] else [])

@[py_mirror "gui.server.DashboardHandler._host_allowed"]
def hostAllowed (c : Config) (host : String) : Bool :=
  if (allowed c).contains "*" then true
  else let n := hostname host; n != "" && (allowed c).contains n

@[py_mirror "gui.server.DashboardHandler._origin_allowed"]
def originAllowed (c : Config) : Option String → Bool
  | none => true
  | some netloc => (allowed c).contains "*" || (allowed c).contains (hostname netloc)

structure Request where
  host : String
  origin : Option String
  /-- `X-AutoSE-Token`, else `?token=`, else `""`. -/
  token : String
  deriving Repr

inductive Decision where
  | ok | misdirected | forbidden | unauthorized
  deriving DecidableEq, Repr

/-- `_authorized`: Host, then Origin, then the token, in that order. -/
@[py_mirror "gui.server.DashboardHandler._authorized"]
def authorize (c : Config) (r : Request) : Decision :=
  if !hostAllowed c r.host then .misdirected
  else if !originAllowed c r.origin then .forbidden
  else if r.token != c.token then .unauthorized
  else .ok

/-- DR-029: "token the browser must present" — nothing is answered without it. -/
@[dr_claim "DR-029.c8"]
theorem token_required (c : Config) (r : Request) (h : authorize c r = .ok) : r.token = c.token := by
  unfold authorize at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · contradiction
  · simp_all

/-- DR-029: the `Host` header must name a host we serve (`*` in `allowed_hosts` is how a server
bound to every interface says every name is one it serves). -/
@[dr_claim "DR-029.c9"]
theorem host_must_be_served (c : Config) (r : Request) (h : authorize c r = .ok) :
    (allowed c).contains "*" = true ∨
      (hostname r.host != "" && (allowed c).contains (hostname r.host)) = true := by
  unfold authorize at h
  by_cases hh : hostAllowed c r.host = true
  · unfold hostAllowed at hh
    by_cases hs : (allowed c).contains "*" = true
    · exact Or.inl hs
    · right; simp only [hs, Bool.false_eq_true, if_false] at hh; exact hh
  · simp [hh] at h

def loopback : Config := { bound := "127.0.0.1", every := false, token := "t0k", port := "8765" }

/-- DNS rebinding: a page on `evil.example` that resolves to 127.0.0.1 names its own host. -/
theorem rebinding_refused :
    authorize loopback { host := "evil.example:8765", origin := some "evil.example:8765", token := "t0k" }
      = .misdirected := by decide +kernel

/-- What "same origin" is: the host we serve, on the port we serve. -/
def sameOrigin (c : Config) (netloc : String) : Bool :=
  (allowed c).contains (hostname netloc) && netloc == hostname netloc ++ ":" ++ c.port

/-- DR-029: "a cross-origin `Origin` is refused". `_origin_allowed` compares the host name only, so
a page served by another local program (`http://localhost:3000`) is not refused by it: only the
token stands between that page and the API. -/
@[dr_refutes "DR-029.c5" "GHSA-h38m-xqhp-7jx9"]
theorem other_port_origin_passes :
    sameOrigin loopback "localhost:3000" = false ∧
    originAllowed loopback (some "localhost:3000") = true ∧
    authorize loopback { host := "localhost:8765", origin := some "localhost:3000", token := "t0k" }
      = .ok := by decide +kernel

end AutoSE.Dashboard.Server
