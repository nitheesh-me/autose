/-
DR-050: Output Shaping, Matching and Hand-Written Rules for Allowances.

Amended on 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq): output shaping is no longer set
aside, the match uses no derivation, and a rule written by hand is the exact command. The rule as
written (`shapedCommandCovered`, DR-050.c3) is stated beside the amendment
(`exactCommandOnly`), and `superseded_by_amendment` proves they cannot both hold. The headline is
the DR as amended.

DR-050.c1, c2, c3, c4, c7 and c8 stay registered out of scope as superseded, pointing here;
c6 ("not saved") is superseded by DR-057.
-/
import AutoSEModel.Approval.OfferClaims
import AutoSEModel.Approval.Rules
import AutoSEModel.Approval.BridgeClaims

namespace AutoSE.DR.DR_050
open AutoSE.Approval
open AutoSE.Allowance (normalise)

/-- The DR's example of a shaped command. -/
def shaped : Req := ⟨"run_command", some "pip install fastapi 2>&1 | tail -3", none, none⟩
/-- An allowance for `pip install`. -/
def pipInstall : Allow := ⟨"run_command", "pip install"⟩

/-- "**The match uses the same derivation**, so an allowance for `pip install` covers
`pip install fastapi 2>&1 | tail -3`." (as written) -/
def shapedCommandCovered : Prop := standingFor noUrl shaped [pipInstall] ≠ none

/-- The amendment: "under DR-048's amendment a standing yes covers the exact command it was given
for, so `pip install -r requirements.txt 2>&1 | tail -5` is covered only by an allowance for that
same text." -/
def exactCommandOnly : Prop :=
  standingFor noUrl shaped [pipInstall] = none ∧
  ∀ (url : Url) (r : Req) (held : List Allow) (a : Allow), r.tool = "run_command" →
    standingFor url r held = some a →
    a ∈ held ∧ ∃ c, r.command = some c ∧ a.pattern = String.ofList (normalise c.toList)

/-- The amendment: "A command rule written by hand is that exact command (`pytest -q`), not a
command's leading words; `rm` and `pip install -r x` are no longer refused as rules for that
reason.": for any text, the rule it gives is the allowance a card for that command would give,
the command itself normalised; the DR's three examples are accepted as such. -/
def handRuleIsExact : Prop :=
  (∀ url p a, allowanceForRule url "run_command" p = .ok a →
    a = ⟨"run_command", norm (String.ofList (AutoSE.Allowance.stripEnds p.toList))⟩) ∧
  (allowanceForRule noUrl "run_command" "  pytest   -q ").toOption =
    some ⟨"run_command", "pytest -q"⟩ ∧
  (allowanceForRule noUrl "run_command" "rm").toOption = some ⟨"run_command", "rm"⟩ ∧
  (allowanceForRule noUrl "run_command" "pip install -r x").toOption =
    some ⟨"run_command", "pip install -r x"⟩

/-- "Adding a rule still answers any waiting call it covers.": for any desk, any session and any
rule added there, every waiting call the session's rules then cover is answered yes. -/
def addingAnswersWaiting : Prop :=
  ∀ (url : Url) (b b' : Bridge.Bridge) (lid : Nat) (pattern : String),
    Bridge.addAllowance url b lid "run_command" pattern "session" = .ok b' →
    ∃ rule, allowanceForRule url "run_command" pattern = .ok rule ∧
      let b1 := Bridge.keep (Bridge.updLive b lid
        (fun l => { l with allowances := Bridge.putA l.allowances rule })) lid
      ∀ l1, Bridge.findLive b1 lid = some l1 → ∀ q ∈ l1.pending, q.decision = none →
        (standingFor url q.req (Bridge.rulesFor b1 l1)).isSome = true →
        ∃ l' ∈ b'.lives, l'.id = lid ∧
          { q with decision := some (Gate.Decision.allow "standing") } ∈ l'.pending

/-- DR-050, as amended, decides that an allowance covers exactly the command it was given for,
shaped or not, that a rule written by hand is such a command, and that adding one answers the
waiting calls it covers. -/
def spec : Prop := exactCommandOnly ∧ handRuleIsExact ∧ addingAnswersWaiting

theorem superseded_by_amendment : ¬ (shapedCommandCovered ∧ exactCommandOnly) :=
  fun ⟨h1, h2, _⟩ => h1 h2

theorem exact_command_only : exactCommandOnly := by
  refine ⟨by decide +kernel, fun url r held a ht hs => ?_⟩
  obtain ⟨hm, c, hc, -, -, hp⟩ := allowance_admits_only_approved url r held a ht hs
  exact ⟨hm, c, hc, hp⟩

/-- **DR-050.c9** (the amendment): a shaped command is covered only by its own text. -/
@[dr_claim "DR-050.c9"]
theorem exact_command_only_claim : exactCommandOnly := exact_command_only

/-- **DR-050.c10** (the amendment): a hand-written rule is the exact command. -/
@[dr_claim "DR-050.c10"]
theorem hand_rule_is_exact : handRuleIsExact :=
  ⟨fun url p a h => (rule_is_the_exact_command.1 url p a h).2, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

/-- **DR-050**, the headline, as amended. -/
@[dr_claim "DR-050"]
theorem holds : spec :=
  ⟨exact_command_only, hand_rule_is_exact, Bridge.adding_answers_waiting_general⟩

end AutoSE.DR.DR_050
