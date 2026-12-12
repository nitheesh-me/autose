/-
The dashboard's local-trust checks (`src/gui/server.py`, DR-029): `DashboardHandler._authorized`
with `_host_allowed`, `_origin_allowed`, `Dashboard.allowed_hosts` and `_hostname`.

Headers are strings; `Origin` is given as the `netloc` `urlparse` reads from it (`none` when the
header is absent or empty, which `_origin_allowed` treats alike), with its scheme as `urlparse`
reads it (lowercased). Whether the bound address is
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

/-- `_origin_allowed` before GHSA-h38m-xqhp-7jx9: the host name only. -/
def originAllowedBefore (c : Config) : Option String → Bool
  | none => true
  | some netloc => (allowed c).contains "*" || (allowed c).contains (hostname netloc)

/-- `_DEFAULT_PORTS`. -/
def defaultPort (scheme : String) : String :=
  if scheme = "http" then "80" else if scheme = "https" then "443" else ""

/-- `_port`: what follows the host `_hostname` reads, after a `:`, else the scheme's default. -/
@[py_mirror "gui.server._port"]
def portOf (netloc scheme : String) : String :=
  let v := (stripL netloc.toList).map lowerC
  let rest := v.drop (hostname netloc).length
  let port := match rest with
    | ':' :: p => p
    | p => p
  if port.isEmpty then defaultPort scheme else String.ofList port

/-- `_origin_allowed`: no `Origin`, or a server on every interface, or an http(s) origin whose
host is one we serve and is the request's own host and port (`Host`). -/
@[py_mirror "gui.server.DashboardHandler._origin_allowed"]
def originAllowed (c : Config) (host scheme : String) : Option String → Bool
  | none => true
  | some netloc =>
    (allowed c).contains "*" ||
      ((scheme == "http" || scheme == "https") &&
        (allowed c).contains (hostname netloc) && hostname netloc == hostname host &&
        portOf netloc scheme == portOf host scheme)

structure Request where
  host : String
  origin : Option String
  /-- The `Origin`'s scheme (`""` when there is none). -/
  scheme : String := "http"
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
  else if !originAllowed c r.host r.scheme r.origin then .forbidden
  else if r.token != c.token then .unauthorized
  else .ok

/-- `_authorized` before GHSA-h38m-xqhp-7jx9. -/
def authorizeBefore (c : Config) (r : Request) : Decision :=
  if !hostAllowed c r.host then .misdirected
  else if !originAllowedBefore c r.origin then .forbidden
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

/-- Before GHSA-h38m-xqhp-7jx9 (untagged since the fix): `_origin_allowed` compared the host
name only, so a page served by another local program (`http://localhost:3000`) was not refused
by it: only the token stood between that page and the API. -/
theorem other_port_origin_passes_before :
    sameOrigin loopback "localhost:3000" = false ∧
    originAllowedBefore loopback (some "localhost:3000") = true ∧
    authorizeBefore loopback
      { host := "localhost:8765", origin := some "localhost:3000", token := "t0k" } = .ok := by
  decide +kernel

/-- DR-029: "a cross-origin `Origin` is refused". Whatever is asked, an answered request either
sent no `Origin`, or reached a server on every interface (where the token is the control that
remains, as for `Host`), or sent its own origin: http or https, a host we serve, and the very
host and port the request went to (`Host`), defaults filled in by scheme. -/
@[dr_claim "DR-029.c5"]
theorem cross_origin_refused (c : Config) (r : Request) (o : String)
    (h : authorize c r = .ok) (ho : r.origin = some o) :
    (allowed c).contains "*" = true ∨
      ((r.scheme = "http" ∨ r.scheme = "https") ∧ (allowed c).contains (hostname o) = true ∧
        hostname o = hostname r.host ∧ portOf o r.scheme = portOf r.host r.scheme) := by
  unfold authorize at h
  by_cases hh : hostAllowed c r.host = true
  · by_cases hg : originAllowed c r.host r.scheme r.origin = true
    · rw [ho] at hg
      simp only [originAllowed, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hg
      rcases hg with hs | ⟨⟨⟨hsch, ha⟩, hn⟩, hp⟩
      · exact Or.inl hs
      · right
        refine ⟨?_, ha, hn, hp⟩
        rcases hsch with hx | hx
        · exact Or.inl hx
        · exact Or.inr hx
    · simp [hh, hg] at h
  · simp [hh] at h

/-- DR-029.c901 (the GHSA-h38m-xqhp-7jx9 amendment): `_origin_allowed` itself, off the
every-interface case, passes an `Origin` only when it is http(s), a host we serve, and the
request's own host and port. -/
@[dr_claim "DR-029.c901"]
theorem origin_is_the_request_s_own (c : Config) (host scheme o : String)
    (hs : (allowed c).contains "*" = false) (h : originAllowed c host scheme (some o) = true) :
    (scheme = "http" ∨ scheme = "https") ∧ (allowed c).contains (hostname o) = true ∧
      hostname o = hostname host ∧ portOf o scheme = portOf host scheme := by
  simp only [originAllowed, hs, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq] at h
  obtain ⟨⟨⟨hsch, ha⟩, hn⟩, hp⟩ := h
  exact ⟨hsch, ha, hn, hp⟩

/-- The advisory's case is refused now: a page on `localhost:3000` calling the dashboard on
`localhost:8765`, token and all. -/
theorem other_port_origin_refused :
    authorize loopback
      { host := "localhost:8765", origin := some "localhost:3000", token := "t0k" } = .forbidden ∧
    authorize loopback
      { host := "localhost:8765", origin := some "localhost:8765", token := "t0k" } = .ok ∧
    authorize loopback
      { host := "localhost:9000", origin := some "localhost:9000", token := "t0k" } = .ok := by
  decide +kernel

end AutoSE.Dashboard.Server
