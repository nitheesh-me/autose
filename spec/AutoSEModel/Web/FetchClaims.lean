/-
DR-023's claims about the mirrors in `AutoSE.Web.Fetch`.

What holds: the check refuses exactly when some resolved, parsable address is non-global (c1);
every connection in a fetch is made right after a passing check of that same URL (c2); a
redirect whose `Location` fails is raised as `BlockedRedirectError` with no connection to it
(c3); both tools open through the guarded opener and turn that error into their own outcome
(c4).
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

/-- Every connection comes straight after a passing check of the same URL, and one check
licenses one connection. -/
def guarded : Option (List Char) → List Ev → Bool
  | _, [] => true
  | _, .check u true :: es => guarded (some u) es
  | _, .check _ false :: es => guarded none es
  | some u, .connect v _ :: es => u == v && guarded none es
  | none, .connect _ _ :: _ => false

theorem redirectRequest_ok {resolve : String → Option (List Addr)} {loc next : List Char}
    (h : redirectRequest resolve loc = .ok next) : next = loc ∧ refuse resolve loc = none := by
  unfold redirectRequest at h
  split at h
  · cases h
  · rename_i hr; cases h; exact ⟨rfl, hr⟩

theorem openChain_guarded (w : World) : ∀ (fuel t : Nat) (visited : List (List Char))
    (url : List Char), guarded (some url) (openChain w fuel t visited url).2 = true
  | fuel, t, visited, url => by
    unfold openChain
    split
    · rfl
    · rfl
    · split
      · simp [guarded]
      · simp [guarded]
      · simp [guarded]
      · split
        · simp [guarded]
        · split
          · simp [guarded]
          · split
            · simp [guarded]
            · rename_i next hn _ _ _
              obtain ⟨rfl, _⟩ := redirectRequest_ok hn
              simp only [guarded, beq_self_eq_true, Bool.true_and]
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
@[dr_claim "DR-023.c2"]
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
    (url loc : List Char) (a : Addr) (rest : List Addr) (r : Refusal)
    (hd : w.dns t (w.connHost url) = some (a :: rest)) (hs : w.serve a url = .redirect loc)
    (hr : refuse (w.dns (t + 1)) loc = some r) :
    redirectRequest (w.dns (t + 1)) loc = .error (.blockedRedirect loc r) ∧
    openChain w fuel t visited url =
      (.error (.blockedRedirect loc r), [.connect url a, .check loc false]) := by
  have hrr : redirectRequest (w.dns (t + 1)) loc = .error (.blockedRedirect loc r) := by
    simp [redirectRequest, hr]
  refine ⟨hrr, ?_⟩
  rw [openChain]
  simp only [hd, hs, hrr]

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
    (∀ c, Out.blocked r ≠ .httpError c) ∧ Out.blocked r ≠ .unreachable := by
  refine ⟨by decide, by decide, rfl, ?_, ?_, fun _ => by simp, by simp⟩
  · intro h; simp [webSearch, h]
  · intro u hu hc
    simp [checkedOpen, hu, hc, handle]

/-! ### DR-023.c6: the address checked is not the address connected to -/

def pub : Addr := ⟨1, true, true⟩
def pub2 : Addr := ⟨2, true, true⟩
def loopback : Addr := ⟨3, true, false⟩

def firstUrl : List Char := "http://pub.test/".toList
end AutoSE.Web.Fetch
