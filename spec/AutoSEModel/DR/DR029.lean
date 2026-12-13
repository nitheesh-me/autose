/-
DR-029: The GUI Adapter Is a Local Web Dashboard, Served by the Standard Library.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-029.toml`, with their reasons:
* DR-029.c1: Packaging/import-structure property, checked by static analysis and the test suite.
* DR-029.c6: Static front-end asset content; UI appearance, not decision logic.
-/
import AutoSEModel.Dashboard.Desk
import AutoSEModel.Dashboard.Live
import AutoSEModel.Dashboard.Queue
import AutoSEModel.Dashboard.Server

namespace AutoSE.DR.DR_029

/-- "frames are numbered and briefly retained so a browser that reloads mid-turn replays what it missed" (DR-029.c2) -/
def c2 : Prop := type_of% @AutoSE.Dashboard.Live.reload_replays_missed

/-- "a second prompt during a running turn is refused with a conflict rather than raced, because `Session` is not concurrent." (DR-029.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Queue.second_prompt_conflicts

/-- "A gated call parks until someone answers it and is *denied* on timeout, so a closed tab cannot leave a shell command pending, and an absent browser cannot let one through." (DR-029.c4) -/
def c4 : Prop := type_of% @AutoSE.Dashboard.Queue.absent_browser_denies

/-- "Loopback by default; a per-run token the browser must present; the `Host` header must name a host we serve (which is what stops DNS rebinding); a cross-origin `Origin` is refused." (DR-029.c5) -/
def c5 : Prop := type_of% @AutoSE.Dashboard.Server.cross_origin_refused

/-- "The dashboard now has a real Stop button over that seam (`POST /api/interrupt`)" (DR-029.c7) -/
def c7 : Prop := type_of% @AutoSE.Dashboard.Desk.stop_button

/-- "token the browser must present" (DR-029.c8) -/
def c8 : Prop := type_of% @AutoSE.Dashboard.Server.token_required

/-- "the `Host` header must name a host we serve (which is what stops DNS rebinding)" (DR-029.c9) -/
def c9 : Prop := type_of% @AutoSE.Dashboard.Server.host_must_be_served

/-- "Now an `Origin`, when sent, must be http or https, name a host we serve, and be the very host and port the request was sent to" (DR-029.c901) -/
def c901 : Prop := type_of% @AutoSE.Dashboard.Server.origin_is_the_request_s_own

open AutoSE.Dashboard.Server in
/-- "Comparing with `Host` rather than the bound port keeps a forwarded port (`ssh -L
9000:localhost:8765`) working." (DR-029.c11): an http(s) origin naming the very host and port the
request was sent to is allowed when that host is served, whatever port the server is bound to; a
page reached through `localhost:9000` on a dashboard bound to 8765 passes. -/
@[dr_claim "DR-029.c11"]
theorem forwarded_port_works (c : Config) (host scheme : String)
    (hs : scheme = "http" ∨ scheme = "https") (hh : (allowed c).contains (hostname host) = true) :
    originAllowed c host scheme (some host) = true ∧
    originAllowed { bound := "127.0.0.1", every := false, token := "t", port := "8765" }
      "localhost:9000" "http" (some "localhost:9000") = true := by
  refine ⟨?_, by decide +kernel⟩
  have hh' : hostname host ∈ allowed c := by simpa using hh
  rcases hs with rfl | rfl <;> simp [originAllowed, hh']

open AutoSE.Dashboard.Server in
/-- "A server bound to every interface still takes any origin, as it takes any `Host`"
(DR-029.c12) -/
@[dr_claim "DR-029.c12"]
theorem every_interface_takes_any (c : Config) (he : c.every = true) (host scheme : String)
    (o : Option String) : hostAllowed c host = true ∧ originAllowed c host scheme o = true := by
  have h : "*" ∈ allowed c := by simp [allowed, he]
  refine ⟨by simp [hostAllowed, h], ?_⟩
  cases o <;> simp [originAllowed, h]

def c11 : Prop := type_of% @forwarded_port_works
def c12 : Prop := type_of% @every_interface_takes_any

/-- DR-029 decides: the dashboard is a local web server on the standard library: frames are numbered
and replayed after a reload, a second prompt during a turn is refused, a gated call waits and is
denied on timeout, and requests must come from loopback with the run's token, a served `Host`
and a matching `Origin`; it has a real Stop. -/
def spec : Prop := c2 ∧ c3 ∧ c4 ∧ c5 ∧ c7 ∧ c8 ∧ c9 ∧ c901 ∧ c11 ∧ c12

/-- **DR-029**, the headline. -/
@[dr_claim "DR-029"]
theorem holds : spec :=
  ⟨@AutoSE.Dashboard.Live.reload_replays_missed, @AutoSE.Dashboard.Queue.second_prompt_conflicts, @AutoSE.Dashboard.Queue.absent_browser_denies, @AutoSE.Dashboard.Server.cross_origin_refused, @AutoSE.Dashboard.Desk.stop_button, @AutoSE.Dashboard.Server.token_required, @AutoSE.Dashboard.Server.host_must_be_served, @AutoSE.Dashboard.Server.origin_is_the_request_s_own, forwarded_port_works, every_interface_takes_any⟩

end AutoSE.DR.DR_029

