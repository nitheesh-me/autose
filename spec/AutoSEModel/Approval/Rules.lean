/-
DR-048's page and whole-tool rules, rules written by hand and saved rules (DR-048 as amended on
2026-12-12, DR-057), on the model of `offer_for`.
-/
import AutoSEModel.Approval.OfferClaims

namespace AutoSE.Approval

open AutoSE.Allowance (normalise onceReason)

/-- No URL is ever parsed in these witnesses. -/
def noUrl : Url := ⟨fun _ => none, fun _ => false, true⟩

/-- The patterns `offer_for` gives a command, or `none` for "only once". -/
def runOffer (c : String) : Option (List String) :=
  match offerFor noUrl ⟨"run_command", some c, none, none⟩ with
  | .ok every => some (every.map (·.pattern))
  | .error _ => none

/-- The refusal of a rule, if refused. -/
def ruleError : Except RuleError Allow → Option RuleError
  | .error e => some e
  | .ok _ => none

/-- Whether allowances for `allowed` answer the command `c` (`standing_for`). -/
def runCovered (allowed : List String) (c : String) : Bool :=
  (standingFor noUrl ⟨"run_command", some c, none, none⟩
    (allowed.map (fun p => ⟨"run_command", p⟩))).isSome

/-- **DR-048.c6.** A page fetch is offered "pages on <host>", and that allowance covers exactly
the fetches whose URL has that host. -/
@[dr_claim "DR-048.c6"]
theorem fetch_covered_by_host (url : Url) (r : Req) (h : String) (ht : r.tool = "fetch_url")
    (hh : r.url.bind url.hostOf = some h) (hne : h ≠ "") :
    offerFor url r = .ok [⟨"fetch_url", h⟩] ∧
    ∀ r' : Req, r'.tool = "fetch_url" →
      (covers url ⟨"fetch_url", h⟩ r' = true ↔ r'.url.bind url.hostOf = some h) := by
  have off : ∀ r' : Req, r'.tool = "fetch_url" → ∀ h', r'.url.bind url.hostOf = some h' →
      h' ≠ "" → offerFor url r' = .ok [⟨"fetch_url", h'⟩] := by
    intro r' ht' h' hh' hne'
    simp [offerFor, textOffer, ht', hh', hne']
  refine ⟨off r ht h hh hne, fun r' ht' => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · have hs : standingFor url r' [⟨"fetch_url", h⟩] = some ⟨"fetch_url", h⟩ := by
      simpa [covers] using hc
    obtain ⟨_, rest, hof⟩ := standing_is_held_offer _ _ _ _ hs
    cases hb : r'.url.bind url.hostOf with
    | none => simp [offerFor, textOffer, ht', hb] at hof
    | some h' =>
      by_cases he : h' = ""
      · simp [offerFor, textOffer, ht', hb, he] at hof
      · rw [off r' ht' h' hb he] at hof
        simp at hof
        rw [hof.1]
  · rw [covers, standingFor, off r' ht' h hc hne]; simp

/-- **DR-048.c7.** Any other gated tool is offered, and covered, as a whole. -/
@[dr_claim "DR-048.c7"]
theorem other_tools_whole (url : Url) (r : Req) (h1 : r.tool ≠ "run_command")
    (h2 : r.tool ≠ "fetch_url") :
    offerFor url r = .ok [⟨r.tool, ""⟩] ∧
    ∀ r' : Req, r'.tool = r.tool → covers url ⟨r.tool, ""⟩ r' = true := by
  have off : ∀ r' : Req, r'.tool = r.tool → offerFor url r' = .ok [⟨r.tool, ""⟩] := by
    intro r' h
    simp [offerFor, textOffer, h, h1, h2]
  exact ⟨off r rfl, fun r' h => by rw [covers, standingFor, off r' h]; simp⟩

/-! ## Rules written by hand, and rules read back -/

/-- A run_command rule is exactly the one allowance a card for that command would offer (the
offer from the call alone, `_offer`: where there is a sandbox, the card's offer itself). -/
theorem rule_is_an_offer (url : Url) (p : String) (a : Allow)
    (h : allowanceForRule url "run_command" p = .ok a) :
    textOffer url ⟨"run_command", some (String.ofList (AutoSE.Allowance.stripEnds p.toList)), none, none⟩ = .ok [a] := by
  unfold allowanceForRule at h
  simp only [beq_self_eq_true, if_true] at h
  split at h
  · cases h
  · split at h
    · next a' rest ho =>
      cases h
      obtain ⟨he, _⟩ := text_run_ok url _ _ ho
      simp at he; rw [ho, he.1, he.2]
    · cases h
    · cases h

/-- **DR-048.c13.** A rule written by hand is held to the same rule: a command rule is the
allowance a card for that command (stripped as `normalise` strips, so `rm -rf build\r` stays
itself) would give, the normalised command and nothing
wider; a command that expands something is refused as a rule. -/
@[dr_claim "DR-048.c13"]
theorem rule_is_the_exact_command :
    (∀ url p a, allowanceForRule url "run_command" p = .ok a →
      textOffer url ⟨"run_command", some (String.ofList (AutoSE.Allowance.stripEnds p.toList)), none, none⟩ = .ok [a] ∧
      a = ⟨"run_command", norm (String.ofList (AutoSE.Allowance.stripEnds p.toList))⟩) ∧
    (∀ url t p a, t ∈ wholeTools → allowanceForRule url t p = .ok a →
      a = ⟨t, ""⟩ ∧ offerFor url ⟨t, none, none, none⟩ = .ok [a]) ∧
    (allowanceForRule noUrl "run_command" "  pytest   -q ").toOption =
      some ⟨"run_command", "pytest -q"⟩ ∧
    (allowanceForRule noUrl "run_command" "rm *").toOption = none ∧
    (allowanceForRule noUrl "run_command" "rm -rf build\r").toOption =
      some ⟨"run_command", "rm -rf build\r"⟩ := by
  refine ⟨fun url p a h => ⟨rule_is_an_offer url p a h, ?_⟩, ?_, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  · have := (text_run_ok url _ _ (rule_is_an_offer url p a h)).1
    simp at this; exact this
  · intro url t p a ht h
    simp [wholeTools] at ht
    rcases ht with rfl | rfl | rfl <;>
      (simp [allowanceForRule, wholeTools] at h; subst h; simp [offerFor, textOffer])

/-- A stored rule is kept only when `allowance_for_rule` accepts it as written. -/
theorem recheck_is_rule (url : Url) (t p : String) (a : Allow) (h : recheckRule url t p = .ok a) :
    allowanceForRule url t p = .ok a ∧ a.pattern = p := by
  unfold recheckRule at h
  split at h
  · next a' ha =>
    split at h
    · next he => cases h; exact ⟨ha, by simpa using he⟩
    · cases h
  · cases h

/-- **DR-048.c14.** A saved command rule keeps its format and now means exactly that command: a
stored `run_command` rule that is kept covers only a call whose command normalises to the rule,
so `pytest` covers `pytest`, not `pytest -q`. -/
@[dr_claim "DR-048.c14"]
theorem saved_rule_means_exactly :
    (∀ url p a, recheckRule url "run_command" p = .ok a → ∀ r held,
      a ∈ held → r.tool = "run_command" → standingFor url r held = some a →
      ∃ c, r.command = some c ∧ norm c = p) ∧
    (recheckRule noUrl "run_command" "pytest").toOption = some ⟨"run_command", "pytest"⟩ ∧
    runCovered ["pytest"] "pytest" = true ∧ runCovered ["pytest"] "pytest -q" = false ∧
    runCovered ["pytest"] "pytest tests/" = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro url p a hr r held _ ht hs
  obtain ⟨_, hp⟩ := recheck_is_rule url _ p a hr
  obtain ⟨_, c, hc, _, _, hpat⟩ := allowance_admits_only_approved url r held a ht hs
  exact ⟨c, hc, by rw [← hp, hpat]; rfl⟩

/-- A URL oracle for the witnesses: one page, on docs.python.org. -/
def docsUrl : Url :=
  ⟨fun u => if u == "https://docs.python.org/3/" then some "docs.python.org" else none,
   fun h => h == "docs.python.org", true⟩

/-- **DR-057.c12.** A stored rule still goes through `allowance_for_rule` and must come back
exactly as written; a command rule means exactly that command, and one that expands something
(`rm *`) is dropped. `rm` and `sudo pytest` are kept, each covering only itself. -/
@[dr_claim "DR-057.c12"]
theorem stored_rules_rechecked :
    (∀ url t p a, recheckRule url t p = .ok a →
      allowanceForRule url t p = .ok a ∧ a.pattern = p) ∧
    (recheckRule noUrl "run_command" "rm *").toOption = none ∧
    (recheckRule noUrl "run_command" "cat $HOME/x").toOption = none ∧
    (recheckRule noUrl "run_command" "rm").toOption = some ⟨"run_command", "rm"⟩ ∧
    runCovered ["rm"] "rm -rf ." = false ∧
    (recheckRule noUrl "run_command" "pytest  -q").toOption = none ∧
    (recheckRule docsUrl "fetch_url" "https://docs.python.org/3/").toOption = none ∧
    (recheckRule docsUrl "fetch_url" "docs.python.org").toOption =
      some ⟨"fetch_url", "docs.python.org"⟩ := by
  exact ⟨recheck_is_rule, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end AutoSE.Approval
