/-
DR-023: Re-Validate the Address Check on Every Redirect Hop.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-023.toml`, with their reasons:
* DR-023.c5: Behaviour of the external urllib runtime.
-/
import AutoSEModel.Web.FetchClaims

namespace AutoSE.DR.DR_023

/-- "`_refuse_non_public_url()` resolves the hostname and refuses if any resolved address is non-global." (DR-023.c1) -/
def c1 : Prop := type_of% @AutoSE.Web.Fetch.refuse_none_iff

/-- "The address check runs on **every hop**, not only the URL the user approved." (DR-023.c2) -/
def c2 : Prop := type_of% @AutoSE.Web.Fetch.every_hop_checked

/-- "re-runs `_refuse_non_public_url()` against each `Location` before following it, raising `BlockedRedirectError` when the destination fails." (DR-023.c3) -/
def c3 : Prop := type_of% @AutoSE.Web.Fetch.failing_location_raised

/-- "Both `fetch_url` and `web_search` go through an opener built with it, and both translate that error into a distinct message naming the refusal" (DR-023.c4) -/
def c4 : Prop := type_of% @AutoSE.Web.Fetch.both_tools_translate

/-- "A public URL can no longer be used to reach a private address by redirection" (DR-023.c6) -/
def c6 : Prop := type_of% @AutoSE.Web.Fetch.public_url_cannot_reach_private

/-- "whose connections resolve the host they are about to connect to once (`_public_addresses`), refuse with `NonPublicAddressError` if any address is not global, and connect only to the addresses of that one answer" (DR-023.c901) -/
def c901 : Prop := type_of% @AutoSE.Web.Fetch.connection_uses_its_own_answer

/-- "The checks before the request and before each redirect stay" (DR-023.c10) -/
def c10 : Prop := type_of% @AutoSE.Web.Fetch.every_hop_checked

/-- DR-023 decides: every hop of a page fetch or web search is checked for a non-public address,
the redirect's `Location` before it is followed and each connection's own address as it is
made, so a public URL cannot be used to reach a private one; both tools name the refusal. -/
def spec : Prop := c1 ∧ c2 ∧ c3 ∧ c4 ∧ c6 ∧ c901 ∧ c10

/-- **DR-023**, the headline. -/
@[dr_claim "DR-023"]
theorem holds : spec :=
  ⟨@AutoSE.Web.Fetch.refuse_none_iff, @AutoSE.Web.Fetch.every_hop_checked, @AutoSE.Web.Fetch.failing_location_raised, @AutoSE.Web.Fetch.both_tools_translate, @AutoSE.Web.Fetch.public_url_cannot_reach_private, @AutoSE.Web.Fetch.connection_uses_its_own_answer, @AutoSE.Web.Fetch.every_hop_checked⟩

end AutoSE.DR.DR_023

