/-
DR-032: The Pro Edition Is the Decision-Record and Knowledge Layer; the Dashboard Ships in Both.

Every rule the claim register samples, as a named `Prop` (the statement of the theorem that
proves it), each quoting the sentence it states, and the headline `spec`, their conjunction:
the rules are independent decisions, each already conditional or universal in its statement.

Registered out of scope in `spec/claims/DR-032.toml`, with their reasons:
* DR-032.c1: Product edition split; the knowledge layer is absent from this source tree.
* DR-032.c2: Superseded by DR-054: forge ships in the free edition, so forge is a tier in this tree.
* DR-032.c4: Superseded by DR-054: forge ships in the free edition, and tuning.forge and prompts.design are honoured (DR-054.c5, proved).
* DR-032.c5: Build/edition packaging property, not runtime behaviour.
-/
import AutoSEModel.Dashboard.Facts

namespace AutoSE.DR.DR_032

/-- "A validator that asks to loop back to `design` is routed to Execute, the same way `craft` handled it before." (DR-032.c3) -/
def c3 : Prop := type_of% @AutoSE.Dashboard.Facts.craft_design_to_execute

/-- DR-032 decides: The Pro Edition Is the Decision-Record and Knowledge Layer; the Dashboard Ships in Both. -/
def spec : Prop := c3

/-- **DR-032**, the headline. -/
@[dr_claim "DR-032"]
theorem holds : spec :=
  @AutoSE.Dashboard.Facts.craft_design_to_execute

end AutoSE.DR.DR_032

