/-
DR-023's claims about the mirrors in `AutoSE.Web.Fetch`.

What holds: the check refuses exactly when some resolved, parsable address is non-global (c1);
every connection in a fetch is made after a passing check of that same URL (c2); a redirect
whose `Location` fails is raised as `BlockedRedirectError` with no connection to it (c3); both
tools open through the guarded opener and turn that error into their own outcome (c4); and,
since GHSA-p87p-2c7r-f56j, no connection reaches an address that is not global, whatever DNS
answers and however urllib reads the host (c6), because the connection checks the one answer it
connects with. All of this is for a fetch with no proxy configured: a request urllib sends to a
proxy goes to the proxy, which resolves the host itself, and is not modelled.

Before that fix the check and the connection each asked DNS, and urllib parsed the host again,
so the address checked need not be the address connected to: `public_url_reaches_private_before`
and `unquoted_host_reaches_private_before`, on `fetchUrlBefore`.
-/
import AutoSEModel.Trace
import AutoSEModel.Web.Fetch

namespace AutoSE.Web.Fetch

/-! ### DR-023.c1: the check -/

/-- DR-023.c1: `_refuse_non_public_url()` resolves the hostname and refuses if any resolved
address is non-global: it lets a URL through exactly when it is http(s) with a host, that host
resolves, and every resolved address that parses is global. -/
@[dr_claim "DR-023.c1"]
theorem refuse_none_iff (resolve : String → Option (List Addr)) (url : List Char) :
    refuse resolve url = none ↔ ∃ h addrs, hostOf url = some h ∧ resolve h = some addrs ∧
      ∀ a ∈ addrs, a.parses = true → a.isGlobal = true := by
  unfold refuse
  cases hh : hostOf url with
  | none => simp
  | some h =>
    cases hr : resolve h with
    | none => simp [hr]
    | some addrs =>
      simp only [hr]
      cases ha : addrs.any (fun a => a.parses && !a.isGlobal)
      · simp only [List.any_eq_false, Bool.and_eq_true, Bool.not_eq_true', not_and,
          Bool.not_eq_false] at ha
        simp only [Bool.false_eq_true, ↓reduceIte, true_iff]
        exact ⟨h, addrs, rfl, hr, ha⟩
      · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at ha
        obtain ⟨a, hin, hp, hg⟩ := ha
        simp only [↓reduceIte, reduceCtorEq, Option.some.injEq, false_iff,
          not_exists, not_and]
        intro h' e he hr' hall
        subst he
        rw [hr] at hr'
        cases hr'
        simp [hall a hin hp] at hg

/-! ### DR-023.c2: every hop is checked before it is connected to -/

/-- Every connection comes after a passing check of the same URL, with nothing but connection
attempts to that URL in between (`_connect_checked` tries each checked address in turn). -/
def guarded : Option (List Char) → List Ev → Bool
  | _, [] => true
  | _, .check u true :: es => guarded (some u) es
  | _, .check _ false :: es => guarded none es
  | some u, .connect v _ :: es => u == v && guarded (some u) es
  | none, .connect _ _ :: _ => false

theorem tryAddrs_guarded (w : World) (url : List Char) (rest : List Ev) : ∀ addrs : List Addr,
    guarded (some url) ((tryAddrs w url addrs).2 ++ rest) = guarded (some url) rest
  | [] => rfl
  | a :: more => by
    unfold tryAddrs
    split
    · simp only [List.cons_append, guarded, beq_self_eq_true, Bool.true_and]
      exact tryAddrs_guarded w url rest more
    · simp [guarded]

theorem redirectRequest_ok {resolve : String → Option (List Addr)} {loc next : List Char}
    (h : redirectRequest resolve loc = .ok next) : next = loc ∧ refuse resolve loc = none := by
  unfold redirectRequest at h
  split at h
  · cases h
  · rename_i hr; cases h; exact ⟨rfl, hr⟩

theorem openChain_guarded (w : World) : ∀ (fuel t : Nat) (visited : List (List Char))
    (url : List Char), guarded (some url) (openChain w fuel t visited url).2 = true
  | fuel, t, visited, url => by
    have hg : ∀ rest, guarded (some url) rest = true → ∀ addrs,
        guarded (some url) ((tryAddrs w url addrs).2 ++ rest) = true := by
      intro rest h addrs; rw [tryAddrs_guarded]; exact h
    have h0 : ∀ addrs, guarded (some url) (tryAddrs w url addrs).2 = true := by
      intro addrs; have := hg [] rfl addrs; simpa using this
    unfold openChain
    split
    · rfl
    · rename_i addrs _
      simp only
      split
      · exact h0 addrs
      · exact h0 addrs
      · exact h0 addrs
      · exact h0 addrs
      · split
        · exact hg _ rfl addrs
        · split
          · exact hg _ rfl addrs
          · split
            · exact hg _ rfl addrs
            · rename_i next hn _ _ _
              obtain ⟨rfl, _⟩ := redirectRequest_ok hn
              apply hg
              simp only [guarded]
              exact openChain_guarded w _ _ _ _

theorem checkedOpen_guarded (w : World) (url : List Char) :
    guarded none (checkedOpen w url).2 = true := by
  unfold checkedOpen
  split
  · rfl
  · simp only [guarded]; exact openChain_guarded w _ _ _ _

/-- DR-023.c2: the address check runs on every hop, not only the URL the user approved: in
every fetch and every search, each connection is made only straight after the check passed on
that very URL — the first one in `fetch_url`/`web_search`, each later one in
`redirect_request`. -/
@[dr_claim "DR-023.c2" "DR-023.c10"]
theorem every_hop_checked (w : World) (url query quoted : List Char) :
    guarded none (fetchUrl w url).2 = true ∧ guarded none (webSearch w query quoted).2 = true := by
  refine ⟨checkedOpen_guarded w url, ?_⟩
  unfold webSearch
  split
  · rfl
  · exact checkedOpen_guarded w _

/-! ### DR-023.c3: a failing `Location` is raised, not followed -/

/-- DR-023.c3: the handler re-runs the check against each `Location` before following it, and
raises `BlockedRedirectError` when it fails: the chain stops there with no connection to it. A
passing `Location` is followed only after its check passed (`every_hop_checked`). -/
@[dr_claim "DR-023.c3"]
theorem failing_location_raised (w : World) (fuel t : Nat) (visited : List (List Char))
    (url loc : List Char) (addrs : List Addr) (evs : List Ev) (r : Refusal)
    (hp : publicAddrs (w.dns t (w.connHost url)) (w.connHost url) = .ok addrs)
    (ht : tryAddrs w url addrs = (some (.redirect loc), evs))
    (hr : refuse (w.dns (t + 1)) loc = some r) :
    redirectRequest (w.dns (t + 1)) loc = .error (.blockedRedirect loc r) ∧
    openChain w fuel t visited url = (.error (.blockedRedirect loc r), evs ++ [.check loc false]) := by
  have hrr : redirectRequest (w.dns (t + 1)) loc = .error (.blockedRedirect loc r) := by
    simp [redirectRequest, hr]
  refine ⟨hrr, ?_⟩
  rw [openChain]
  simp only [hp, ht, hrr]

/-! ### DR-023.c4: both tools, one opener, a distinct outcome -/

/-- DR-023.c4: both `fetch_url` and `web_search` open through `_guarded_opener` (built with
`_GuardedRedirectHandler`) after the same check, catch `BlockedRedirectError` before
`HTTPError`, and turn it into an outcome carrying the refusal, distinct from an HTTP failure or
an unreachable host. -/
@[dr_claim "DR-023.c4"]
theorem both_tools_translate (w : World) (url query quoted : List Char) (loc : List Char)
    (r : Refusal) :
    (toolFacts.all fun f => f.2.1 == "_guarded_opener" &&
      (f.2.2.idxOf "BlockedRedirectError" < f.2.2.idxOf "HTTPError")) = true ∧
    openerHandlers.contains "_GuardedRedirectHandler" = true ∧
    fetchUrl w url = checkedOpen w url ∧
    ((stripS query).isEmpty = false → webSearch w query quoted = checkedOpen w (searchPrefix ++ quoted)) ∧
    (∀ u, refuse (w.dns 0) u = none →
      (openChain w chainFuel 1 [] u).1 = .error (.blockedRedirect loc r) →
      (checkedOpen w u).1 = .blocked r) ∧
    (∀ c, Out.blocked r ≠ .httpError c) ∧ Out.blocked r ≠ .unreachable ∧
    Out.blocked r ≠ .connectRefused r := by
  refine ⟨by decide, by decide, rfl, ?_, ?_, fun _ => by simp, by simp, by simp⟩
  · intro h; simp [webSearch, h]
  · intro u hu hc
    simp [checkedOpen, hu, hc, handle]

/-! ### DR-023.c6: the address connected to is the address checked -/

/-- No connection in a trace goes to an address that parses and is not global. -/
def safeConnects (evs : List Ev) : Bool :=
  evs.all fun
    | .connect _ a => !(a.parses && !a.isGlobal)
    | .check _ _ => true

theorem publicAddrs_ok {answer : Option (List Addr)} {host : String} {addrs : List Addr}
    (h : publicAddrs answer host = .ok addrs) : ∀ a ∈ addrs, a.parses = true ∧ a.isGlobal = true := by
  unfold publicAddrs at h
  split at h
  · cases h
  · rename_i all
    split at h
    · cases h
    · rename_i hany
      cases h
      intro a ha
      obtain ⟨hin, hp⟩ := List.mem_filter.mp ha
      simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true,
        not_exists, not_and] at hany
      refine ⟨hp, ?_⟩
      cases hg : a.isGlobal
      · exact absurd hg (hany a hin hp)
      · rfl

theorem tryAddrs_safe (w : World) (url : List Char) (rest : List Ev) : ∀ addrs : List Addr,
    (∀ a ∈ addrs, a.parses = true ∧ a.isGlobal = true) →
    safeConnects ((tryAddrs w url addrs).2 ++ rest) = safeConnects rest
  | [], _ => rfl
  | a :: more, h => by
    have ha := h a (List.mem_cons_self ..)
    have hm : ∀ b ∈ more, b.parses = true ∧ b.isGlobal = true :=
      fun b hb => h b (List.mem_cons_of_mem _ hb)
    unfold tryAddrs
    split
    · have := tryAddrs_safe w url rest more hm
      simp only [safeConnects, List.cons_append, List.all_cons, ha.1, ha.2] at this ⊢
      simpa using this
    · simp [safeConnects, ha.1, ha.2]

/-- Every connection a checked opener makes, on every hop, goes to a global address: whatever
DNS answers at each moment, and whatever host urllib connects to. -/
theorem openChain_safe (w : World) : ∀ (fuel t : Nat) (visited : List (List Char))
    (url : List Char), safeConnects (openChain w fuel t visited url).2 = true
  | fuel, t, visited, url => by
    unfold openChain
    split
    · rfl
    · rename_i addrs hp
      have hs := tryAddrs_safe w url
      have hok := publicAddrs_ok hp
      have h0 : safeConnects (tryAddrs w url addrs).2 = true := by
        have := hs [] addrs hok; simpa [safeConnects] using this
      simp only
      split
      · exact h0
      · exact h0
      · exact h0
      · exact h0
      · split
        · rw [hs _ addrs hok]; rfl
        · split
          · rw [hs _ addrs hok]; rfl
          · split
            · rw [hs _ addrs hok]; rfl
            · rw [hs _ addrs hok]
              simp only [safeConnects, List.all_cons, Bool.true_and]
              exact openChain_safe w _ _ _ _

/-- DR-023.c6: a public URL can no longer be used to reach a private address by redirection,
nor without one, when no proxy is configured. For every world (DNS answers that change between lookups included, and any
host urllib reads from a URL) and every URL, no connection `fetch_url` or `web_search` makes
goes to an address that parses and is not global. -/
@[dr_claim "DR-023.c6"]
theorem public_url_cannot_reach_private (w : World) (url query quoted : List Char) :
    safeConnects (fetchUrl w url).2 = true ∧ safeConnects (webSearch w query quoted).2 = true := by
  have hc : ∀ u, safeConnects (checkedOpen w u).2 = true := by
    intro u
    unfold checkedOpen
    split
    · rfl
    · simp only [safeConnects, List.all_cons, Bool.true_and]
      exact openChain_safe w _ _ _ _
  refine ⟨hc url, ?_⟩
  unfold webSearch
  split
  · rfl
  · exact hc _

theorem tryAddrs_connects (w : World) (url : List Char) : ∀ (addrs : List Addr), ∀ e ∈ (tryAddrs w url addrs).2,
    ∃ a ∈ addrs, e = .connect url a
  | [], e, he => by simp [tryAddrs] at he
  | a :: more, e, he => by
    unfold tryAddrs at he
    split at he
    · rcases List.mem_cons.mp he with h | h
      · exact ⟨a, List.mem_cons_self .., h⟩
      · obtain ⟨b, hb, rfl⟩ := tryAddrs_connects w url more e h
        exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩
    · simp only [List.mem_singleton] at he
      exact ⟨a, List.mem_cons_self .., he⟩

/-- DR-023.c901 (the GHSA-p87p-2c7r-f56j amendment): a connection resolves its host once,
refuses if any address that parses is not global, and connects only to addresses of that one
answer: every connection a hop makes is to an address `_public_addresses` returned from the
answer it was given, and each of those is in the answer, parses, and is global. -/
@[dr_claim "DR-023.c901"]
theorem connection_uses_its_own_answer (w : World) (url : List Char) (answer : Option (List Addr))
    (host : String) (addrs : List Addr) (h : publicAddrs answer host = .ok addrs) :
    (∀ e ∈ (tryAddrs w url addrs).2, ∃ a ∈ addrs, e = .connect url a) ∧
    (∀ a ∈ addrs, (∃ all, answer = some all ∧ a ∈ all) ∧ a.parses = true ∧ a.isGlobal = true) ∧
    (∀ all, answer = some all → all.any (fun a => a.parses && !a.isGlobal) = true →
      publicAddrs answer host = .error (.connectRefused (.nonPublic host))) := by
  refine ⟨tryAddrs_connects w url addrs, ?_, ?_⟩
  · intro a ha
    refine ⟨?_, publicAddrs_ok h a ha⟩
    unfold publicAddrs at h
    split at h
    · cases h
    · rename_i all
      split at h
      · cases h
      · cases h; exact ⟨all, rfl, (List.mem_filter.mp ha).1⟩
  · intro all hall hany
    subst hall
    simp [publicAddrs, hany]

def pub : Addr := ⟨1, true, true⟩
def pub2 : Addr := ⟨2, true, true⟩
def loopback : Addr := ⟨3, true, false⟩

def firstUrl : List Char := "http://pub.test/".toList
def rebindUrl : List Char := "http://rebind.test/latest/meta-data/".toList

/-- An attacker's name server for `rebind.test` (TTL 0) answers the guard's lookup (the 3rd of
the fetch, `t = 2`) with a public address and the connection's lookup (`t = 3`) with
`127.0.0.1`. `pub.test` answers `302 Location: http://rebind.test/latest/meta-data/`. urllib and
the guard agree on every host. -/
def rebindWorld : World where
  dns t h :=
    if h = "pub.test" then some [pub]
    else if h = "rebind.test" then (if t ≤ 2 then some [pub2] else some [loopback])
    else none
  connHost u := (hostOf u).getD ""
  serve a _ := if a = pub then .redirect rebindUrl else .page

/-- Now: the redirect check passes on the public answer, and the hop's connection is refused on
the loopback one, with no connection made to it. -/
theorem rebind_trace :
    fetchUrl rebindWorld firstUrl =
      (.connectRefused (.nonPublic "rebind.test"),
        [.check firstUrl true, .connect firstUrl pub, .check rebindUrl true]) := by
  decide +kernel

/-- Before GHSA-p87p-2c7r-f56j: the same world reached `127.0.0.1`. -/
theorem rebind_trace_before :
    fetchUrlBefore rebindWorld firstUrl =
      (.page, [.check firstUrl true, .connect firstUrl pub, .check rebindUrl true,
        .connect rebindUrl loopback]) := by
  decide +kernel

/-- DR-023.c6, refuted before GHSA-p87p-2c7r-f56j (untagged since the fix): a public URL could
still be used to reach a private address by redirection. The guard resolved the `Location`'s
host and urllib resolved it again to connect; an answer that changed in between (DNS rebinding)
was never checked. -/
theorem public_url_reaches_private_before :
    ¬ ∀ (w : World) (url : List Char), refuse (w.dns 0) url = none →
      safeConnects (fetchUrlBefore w url).2 = true := by
  intro h
  have := h rebindWorld firstUrl (by decide +kernel)
  rw [rebind_trace_before] at this
  exact absurd this (by decide +kernel)

/-- The second way in, with a resolver that never changes its answers: urllib unquotes the host
(`a%2epriv.evil.test` → `a.priv.evil.test`) and the guard does not, so the guard checks one name
and urllib connects to another. -/
def pctUrl : List Char := "http://a%2epriv.evil.test/x".toList

def pctWorld : World where
  dns _ h :=
    if h = "pub.test" then some [pub]
    else if h = "a%2epriv.evil.test" then some [pub2]
    else if h = "a.priv.evil.test" then some [loopback]
    else none
  connHost u := if u = pctUrl then "a.priv.evil.test" else (hostOf u).getD ""
  serve a _ := if a = pub then .redirect pctUrl else .page

/-- Now: the connection checks the name urllib connects to, and refuses it. -/
theorem unquoted_host_refused :
    (fetchUrl pctWorld firstUrl).1 = .connectRefused (.nonPublic "a.priv.evil.test") ∧
      safeConnects (fetchUrl pctWorld firstUrl).2 = true := by decide +kernel

/-- Before the fix (untagged): the parser split reached `127.0.0.1`. -/
theorem unquoted_host_reaches_private_before :
    safeConnects (fetchUrlBefore pctWorld firstUrl).2 = false := by decide +kernel

/-- Before the fix, with a resolver whose answers did not change and a urllib that connected to
the host the guard parsed, no connection reached a non-global address: c6 failed only through
those two gaps. -/
theorem openChain_safe_before (w : World) (hs : ∀ t t' h, w.dns t h = w.dns t' h)
    (hc : ∀ u h, hostOf u = some h → w.connHost u = h) : ∀ (fuel t s : Nat)
    (visited : List (List Char)) (url : List Char), refuse (w.dns s) url = none →
      safeConnects (openChainBefore w fuel t visited url).2 = true
  | fuel, t, s, visited, url, hr => by
    obtain ⟨h, addrs, hh, hres, hall⟩ := (refuse_none_iff _ _).mp hr
    have hconn : w.dns t (w.connHost url) = some addrs := by
      rw [hc url h hh, hs t s h, hres]
    have hsafe : ∀ a ∈ addrs, a.parses = false ∨ a.isGlobal = true := by
      intro a ha
      cases hp : a.parses
      · exact Or.inl rfl
      · exact Or.inr (hall a ha hp)
    unfold openChainBefore
    rw [hconn]
    match addrs, hsafe with
    | [], _ => rfl
    | a :: _, hsafe =>
      have ha := hsafe a (List.mem_cons_self ..)
      simp only
      split
      · simp [safeConnects, ha]
      · simp [safeConnects, ha]
      · simp [safeConnects, ha]
      · split
        · simp [safeConnects, ha]
        · split
          · simp [safeConnects, ha]
          · split
            · simp [safeConnects, ha]
            · rename_i next hn _ _ _
              obtain ⟨rfl, hok⟩ := redirectRequest_ok hn
              have ha' : (!(a.parses && !a.isGlobal)) = true := by
                rcases ha with h | h <;> simp [h]
              simp only [safeConnects, List.all_cons, ha', Bool.true_and]
              exact openChain_safe_before w hs hc _ (t + 2) (t + 1) (next :: visited) next hok

theorem stable_world_connects_only_global_before (w : World)
    (hs : ∀ t t' h, w.dns t h = w.dns t' h)
    (hc : ∀ u h, hostOf u = some h → w.connHost u = h) (url : List Char) :
    safeConnects (fetchUrlBefore w url).2 = true := by
  simp only [fetchUrlBefore, checkedOpenBefore]
  split
  · rfl
  · rename_i hr
    simp only [safeConnects, List.all_cons, Bool.true_and]
    exact openChain_safe_before w hs hc _ _ 0 _ _ hr

end AutoSE.Web.Fetch
