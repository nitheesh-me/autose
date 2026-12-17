/-
DR-052: Command Chains in Allowances.

Superseded in full by its own amendment of 2026-12-12 (GHSA-6r79-m84v-487c,
GHSA-h364-hrpq-qcrq), which DR-048's amendment carries: a chain is one command, and "Always
allow" on it covers exactly that chain. The original rule, an allowance per part, is stated as
`partByPart`; the amended one as `chainIsOneCommand`; `superseded_by_amendment` proves they
cannot both hold. The headline is the amended rule.

The original rules (DR-052.c1 to c6) stay registered out of scope as superseded, each pointing
here.
-/
import AutoSEModel.Approval.OfferClaims
import AutoSEModel.Approval.Rules

namespace AutoSE.DR.DR_052
open AutoSE.Approval
open AutoSE.Allowance (normalise)

/-- The chain of the DR's example. -/
def chain : Req := ⟨"run_command", some "cd app && python gen_docs.py", none, none⟩
/-- Its second part, alone. -/
def part : Req := ⟨"run_command", some "python gen_docs.py", none, none⟩

/-- "Otherwise \"Always allow\" grants one allowance per distinct part": what "Always allow" on
the chain offers holds an allowance for `python gen_docs.py`. (As written; superseded.) -/
def partByPart : Prop :=
  ∀ as, (offerFor noUrl chain).toOption = some as → ⟨"run_command", "python gen_docs.py"⟩ ∈ as

/-- "Under DR-048's amendment a standing yes covers the exact command it was given for, and a
chain is one command: \"Always allow\" on `cd app && python gen_docs.py` covers exactly that
chain, never `python gen_docs.py` alone or a chain that reuses its parts.": for every command,
an allowance that covers it was given for that very text, normalised; and the DR's chain is
offered as one allowance. -/
def chainIsOneCommand : Prop :=
  (∀ (url : Url) (r : Req) (held : List Allow) (a : Allow), r.tool = "run_command" →
    standingFor url r held = some a →
    a ∈ held ∧ ∃ c, r.command = some c ∧ a.pattern = String.ofList (normalise c.toList)) ∧
  (offerFor noUrl chain).toOption = some [⟨"run_command", "cd app && python gen_docs.py"⟩]

/-- DR-052, as amended, decides that a command chain is one command: allowing it allows exactly
that chain and none of its parts. -/
def spec : Prop := chainIsOneCommand

/-- The rule as written and the amendment cannot both hold. -/
theorem superseded_by_amendment : ¬ (partByPart ∧ chainIsOneCommand) := by
  rintro ⟨h1, -, h2⟩
  have := h1 _ h2
  simp at this

theorem chain_is_one_command : chainIsOneCommand := by
  refine ⟨fun url r held a ht hs => ?_, by decide +kernel⟩
  obtain ⟨hm, c, hc, -, -, hp⟩ := allowance_admits_only_approved url r held a ht hs
  exact ⟨hm, c, hc, hp⟩

/-- **DR-052.c7** (the amendment): a chain is one command. -/
@[dr_claim "DR-052.c7"]
theorem chain_is_one_command_claim : chainIsOneCommand := chain_is_one_command

/-- **DR-052**, the headline, as amended. -/
@[dr_claim "DR-052"]
theorem holds : spec := chain_is_one_command

/-- The part alone is not covered by the chain's allowance. -/
example : standingFor noUrl part [⟨"run_command", "cd app && python gen_docs.py"⟩] = none := by
  decide +kernel

end AutoSE.DR.DR_052
