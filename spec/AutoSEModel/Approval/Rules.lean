/-
DR-048 (what a standing yes covers), DR-050 (output shaping, rules by hand), the rest of
DR-052, and DR-057's re-check, on the character-level model of `offer_for`.
-/
import AutoSEModel.Approval.OfferClaims

namespace AutoSE.Approval

open AutoSE.Allowance (Pattern patternFrom patternFromAux)

/-- No URL is ever parsed in these witnesses. -/
def noUrl : Url := ⟨fun _ => none, fun _ => false⟩

/-- The patterns `offer_for` gives a command, or `none` for "only once". -/
def runOffer (c : String) : Option (List String) :=
  match offerFor noUrl ⟨"run_command", some c, none⟩ with
  | .ok every => some (every.map (·.pattern))
  | .error _ => none

/-- The refusal of a rule, if refused. -/
def ruleError : Except RuleError Allow → Option RuleError
  | .error e => some e
  | .ok _ => none

/-- Whether allowances for `allowed` answer the command `c` (`standing_for`). -/
def runCovered (allowed : List String) (c : String) : Bool :=
  (standingFor noUrl ⟨"run_command", some c, none⟩
    (allowed.map (fun p => ⟨"run_command", p⟩))).isSome

theorem patternFromAux_prefix : ∀ (fuel : Nat) (ws p : AutoSE.Allowance.Words),
    patternFromAux fuel ws = some p → p <+: ws := by
  intro fuel
  induction fuel with
  | zero => intro ws p h; simp [patternFromAux] at h
  | succ n ih =>
    intro ws p h
    match ws with
    | [] => simp [patternFromAux] at h
    | program :: rest =>
      simp only [patternFromAux] at h
      repeat' split at h
      all_goals first
        | (simp at h; done)
        | (simp at h; subst h; simp; done)
        | (simp only [Option.map_eq_some_iff] at h; obtain ⟨inner, hi, rfl⟩ := h
           have := ih _ _ hi; simp_all [List.cons_prefix_cons]; done)

theorem commandPattern_ok (part : Str) (p : Pattern) (h : commandPattern part = .ok p) :
    hasSyntax (withoutOutputShaping part) = false ∧
    ∃ ws, shlexSplit (withoutOutputShaping part) = some ws ∧ patternFrom ws = some p := by
  unfold commandPattern at h
  simp only at h
  split at h
  · cases h
  · next hs =>
    refine ⟨by simpa using hs, ?_⟩
    split at h
    · cases h
    · cases h
    · next w ws hw =>
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · next q hq => cases h; exact ⟨w :: ws, hw, hq⟩
          · cases h

/-- **DR-048.c2.** A command is covered by its leading words: the pattern is always a prefix of
the command's words, and the DR's examples come out as it says. -/
@[dr_claim "DR-048.c2"]
theorem commands_covered_by_leading_words :
    (∀ part p, commandPattern part = .ok p →
      ∃ ws, shlexSplit (withoutOutputShaping part) = some ws ∧ p <+: ws) ∧
    runOffer "git status --short" = some ["git status"] ∧
    runOffer "npm run test -- -u" = some ["npm run test"] ∧
    runOffer "node manage.js migrate" = some ["node manage.js"] ∧
    runOffer "node -m pytest -q tests" = some ["node -m pytest"] ∧
    runOffer "uv run pytest -x" = some ["uv run pytest"] ∧
    runCovered ["git status"] "git push" = false := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro part p h
  obtain ⟨_, ws, hw, hp⟩ := commandPattern_ok part p h
  exact ⟨ws, hw, patternFromAux_prefix _ _ _ hp⟩

theorem key_pattern_inj (t p q : String) (h : (Allow.mk t p).key = (Allow.mk t q).key) :
    p = q := by
  simp only [Allow.key] at h
  have := congrArg String.toList h
  simp [String.toList_append] at this
  exact String.toList_inj.mp this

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
    simp [offerFor, ht', hh', hne']
  refine ⟨off r ht h hh hne, fun r' ht' => ⟨fun hc => ?_, fun hc => ?_⟩⟩
  · simp only [covers, standingFor] at hc
    split at hc
    · next first rest hof =>
      simp only [offerFor, ht'] at hof
      simp at hof
      split at hof
      · next h' hh' =>
        split at hof
        · cases hof
        · simp at hof; obtain ⟨rfl, rfl⟩ := hof
          by_cases hk : h' = h
          · subst hk; exact hh'
          · exfalso
            have hne' : ((Allow.mk "fetch_url" h).key == (Allow.mk "fetch_url" h').key) = false := by
              simp only [beq_eq_false_iff_ne]
              exact fun e => hk (key_pattern_inj _ _ _ e).symm
            simp [List.all, List.any, hne'] at hc
      · cases hof
    · simp at hc
  · rw [covers, standingFor, off r' ht' h hc hne]; simp

/-- **DR-048.c7.** Any other gated tool is offered, and covered, as a whole. -/
@[dr_claim "DR-048.c7"]
theorem other_tools_whole (url : Url) (r : Req) (h1 : r.tool ≠ "run_command")
    (h2 : r.tool ≠ "fetch_url") :
    offerFor url r = .ok [⟨r.tool, ""⟩] ∧
    ∀ r' : Req, r'.tool = r.tool → covers url ⟨r.tool, ""⟩ r' = true := by
  have off : ∀ r' : Req, r'.tool = r.tool → offerFor url r' = .ok [⟨r.tool, ""⟩] := by
    intro r' h
    simp [offerFor, h, h1, h2]
  exact ⟨off r rfl, fun r' h => by rw [covers, standingFor, off r' h]; simp⟩

/-! ## DR-050: output shaping, and rules written by hand -/

/-- The verdict on a part depends only on the part with its shaping set aside. -/
theorem judged_after_shaping (a b : Str) (h : withoutOutputShaping a = withoutOutputShaping b) :
    commandPattern a = commandPattern b := by
  simp only [commandPattern, h]

/-- **DR-050.c1.** A trailing pipe into each read-only filter, and each form of output sent to
`/dev/null` or `2>&1`, is removed; what remains is judged by DR-048's rules unchanged. -/
@[dr_claim "DR-050.c1"]
theorem output_shaping_removed :
    filterNames = ["tail".toList, "head".toList, "grep".toList, "egrep".toList,
      "fgrep".toList, "wc".toList, "cat".toList] ∧
    filterNames.all (fun n =>
      withoutOutputShaping ("pytest -q | ".toList ++ n ++ " -n 3".toList) == "pytest -q".toList &&
      withoutOutputShaping ("pytest -q|".toList ++ n) == "pytest -q".toList) ∧
    ["2>&1", ">/dev/null", "> /dev/null", "1>/dev/null", "2>/dev/null", "2> /dev/null",
      "&>/dev/null"].all (fun d =>
      withoutOutputShaping ("pytest -q ".toList ++ d.toList) == "pytest -q".toList) ∧
    withoutOutputShaping "pip install -r requirements.txt 2>&1 | tail -5".toList =
      "pip install -r requirements.txt".toList ∧
    (∀ a b, withoutOutputShaping a = withoutOutputShaping b →
      commandPattern a = commandPattern b) := by
  exact ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, judged_after_shaping⟩

/-- Whatever shell syntax is left once shaping is set aside means "only once". -/
theorem syntax_left_means_once (part : Str) (h : hasSyntax (withoutOutputShaping part) = true) :
    commandPattern part = .error .it := by
  simp [commandPattern, h]

theorem hasSyntax_append (pre post : Str) (h : hasSyntax post = true) :
    hasSyntax (pre ++ post) = true := by
  induction pre with
  | nil => simpa using h
  | cons c cs ih => simp [hasSyntax, ih]

/-- **DR-048.c17.** A command that expands a variable is only once: wherever a `$` the shell
expands (`$HOME`, `$PWD`, `$1`, `$'…'`) is left once output shaping is set aside, no standing
yes is offered, so a person reads it. -/
@[dr_claim "DR-048.c17"]
theorem variable_means_once (part pre post : Str) (x : Char) (hx : expands x = true)
    (h : withoutOutputShaping part = pre ++ '$' :: x :: post) :
    commandPattern part = .error .it := by
  apply syntax_left_means_once
  rw [h]
  apply hasSyntax_append
  simp [hasSyntax, hx]

/-- The advisory's commands under an allowance for `cat`, `ls`: none is covered now. -/
example :
    runCovered ["cat", "ls"] "cat $PWD/../secret.txt" = false ∧
    runCovered ["cat", "ls"] "cd $OLDPWD&&ls" = false ∧
    runCovered ["cat"] "cat \"$PWD\"/../x" = false ∧
    runCovered ["cat"] "cat src/main.py" = true := by decide +kernel

/-- **DR-050.c7.** `sort`, `uniq` and `tee` are not filters: a pipe into them stays. -/
@[dr_claim "DR-050.c7"]
theorem sort_uniq_tee_not_filters :
    ["sort".toList, "uniq".toList, "tee".toList].all (· ∉ filterNames) ∧
    runOffer "pytest | sort" = none ∧ runOffer "pytest | uniq" = none ∧
    runOffer "pytest | tee out.txt" = none ∧ runOffer "pytest | sort -o out.txt" = none := by
  decide +kernel

/-- **DR-050.c8.** A pipe into anything else, or a redirect into a file, still means "only
once": any syntax left after shaping refuses the part, and the DR's shapes are refused. -/
@[dr_claim "DR-050.c8"]
theorem other_pipes_and_redirects_once :
    (∀ part, hasSyntax (withoutOutputShaping part) = true → commandPattern part = .error .it) ∧
    runOffer "pytest | xargs rm" = none ∧ runOffer "pytest > out.txt" = none ∧
    runOffer "pytest >> log.txt" = none ∧ runOffer "pytest 2> err.txt" = none ∧
    runOffer "pytest | grep x > out.txt" = none ∧ runOffer "pytest > /dev/null.txt" = none := by
  exact ⟨syntax_left_means_once, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- `standing_for` needs every allowance `offer_for` would give the call. -/
theorem standing_needs_offer (url : Url) (r : Req) (held : List Allow) (a : Allow)
    (h : standingFor url r held = some a) :
    ∃ every, offerFor url r = .ok every ∧ ∀ n ∈ every, held.any (·.key == n.key) = true := by
  unfold standingFor at h
  split at h
  · next first rest hof =>
    split at h
    · next hall => exact ⟨_, hof, by simpa using hall⟩
    · cases h
  · cases h

/-- **DR-050.c3.** The match uses the same derivation: `standing_for` re-derives the call's
allowances with `offer_for`, so an allowance for `pip install` covers
`pip install fastapi 2>&1 | tail -3`. -/
@[dr_claim "DR-050.c3"]
theorem match_uses_same_derivation :
    (∀ url r held a, standingFor url r held = some a →
      ∃ every, offerFor url r = .ok every ∧ ∀ n ∈ every, held.any (·.key == n.key) = true) ∧
    runCovered ["pip install"] "pip install fastapi 2>&1 | tail -3" = true := by
  exact ⟨standing_needs_offer, by decide +kernel⟩

/-- A run_command rule is exactly the one allowance a card for that command would offer. -/
theorem rule_is_an_offer (url : Url) (p : String) (a : Allow)
    (h : allowanceForRule url "run_command" p = .ok a) :
    offerFor url ⟨"run_command", some (String.ofList (strip p.toList)), none⟩ = .ok [a] := by
  unfold allowanceForRule at h
  simp only [beq_self_eq_true, if_true] at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h
    · cases h
    · next a' ho =>
      split at h
      · cases h
      · split at h
        · cases h; exact ho
        · cases h

/-- **DR-050.c4.** A hand-written command rule never covers more than answering a card could:
it is the allowance the card for that very command offers. A whole-tool rule is the tool's own
offer. `pip install -r x` is refused with "write pip install"; `rm` is refused. -/
@[dr_claim "DR-050.c4"]
theorem rule_never_wider_than_a_card :
    (∀ url p a, allowanceForRule url "run_command" p = .ok a →
      offerFor url ⟨"run_command", some (String.ofList (strip p.toList)), none⟩ = .ok [a]) ∧
    (∀ url t p a, t ∈ wholeTools → allowanceForRule url t p = .ok a →
      a = ⟨t, ""⟩ ∧ offerFor url ⟨t, none, none⟩ = .ok [a]) ∧
    ruleError (allowanceForRule noUrl "run_command" "pip install -r x") =
      some (.writeThat "pip install") ∧
    (allowanceForRule noUrl "run_command" "rm").toOption = none := by
  refine ⟨rule_is_an_offer, ?_, by decide +kernel, by decide +kernel⟩
  intro url t p a ht h
  simp [wholeTools] at ht
  rcases ht with rfl | rfl | rfl <;>
    (simp [allowanceForRule, wholeTools] at h; subst h; simp [offerFor])

/-! ## DR-052: chains, continued -/

/-- **DR-052.c3.** "Always allow" grants one allowance per distinct part: the offer is the
distinct patterns of the chain's parts, one allowance each. -/
@[dr_claim "DR-052.c3"]
theorem one_allowance_per_distinct_part (c : Str) (ps : List Pattern)
    (h : chainPatterns c = .ok ps) :
    ps.Nodup ∧ (∀ part ∈ splitChain c, neutralPart part = true ∨
      ∃ q, commandPattern part = .ok q ∧ q ∈ ps) ∧
    runOffer "pip install x && pytest" = some ["pip install", "pytest"] ∧
    runOffer "pytest && cd app && pytest" = some ["pytest"] := by
  exact ⟨chainGo_nodup _ _ _ _ List.nodup_nil h, (chainGo_ok _ _ _ _ h).2, by decide +kernel,
    by decide +kernel⟩

/-- **DR-052.c5.** A rule written by hand stays one command; a chain is refused as a rule. -/
@[dr_claim "DR-052.c5"]
theorem rule_is_one_command :
    (∀ url p a, allowanceForRule url "run_command" p = .ok a →
      ∃ every, offerFor url ⟨"run_command", some (String.ofList (strip p.toList)), none⟩ =
        .ok every ∧ every.length = 1) ∧
    ruleError (allowanceForRule noUrl "run_command" "pip install x && pytest") = some .chain := by
  exact ⟨fun url p a h => ⟨[a], rule_is_an_offer url p a h, rfl⟩, by decide +kernel⟩

/-- **DR-052.c6.** Quoted text that contains shell syntax stays once-only. -/
@[dr_claim "DR-052.c6"]
theorem quoted_syntax_once :
    runOffer "echo 'a && b'" = none ∧ runOffer "echo \"a; b\"" = none ∧
    runOffer "pytest -k 'a | b'" = none ∧ runOffer "python x.py '$(id)'" = none := by
  decide +kernel

/-! ## DR-057: rules read back are checked again -/

/-- A URL oracle for the witnesses: one page, on docs.python.org. -/
def docsUrl : Url :=
  ⟨fun u => if u == "https://docs.python.org/3/" then some "docs.python.org" else none,
   fun h => h == "docs.python.org"⟩

/-- **DR-057.c5.** A stored rule is kept only when `allowance_for_rule` accepts it and gives it
back exactly as written; `rm`, a wrapper and a tidied URL are dropped. -/
@[dr_claim "DR-057.c5"]
theorem stored_rules_rechecked :
    (∀ url t p a, recheckRule url t p = .ok a →
      allowanceForRule url t p = .ok a ∧ a.pattern = p) ∧
    (recheckRule noUrl "run_command" "rm").toOption = none ∧
    (recheckRule noUrl "run_command" "sudo pytest").toOption = none ∧
    (recheckRule docsUrl "fetch_url" "https://docs.python.org/3/").toOption = none ∧
    (recheckRule docsUrl "fetch_url" "docs.python.org").toOption =
      some ⟨"fetch_url", "docs.python.org"⟩ ∧
    (allowanceForRule noUrl "run_command" "node 'my script.js'").toOption =
      some ⟨"run_command", "node my script.js"⟩ ∧
    (recheckRule noUrl "run_command" "node my script.js").toOption = none := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩
  intro url t p a h
  unfold recheckRule at h
  split at h
  · next a' ha =>
    split at h
    · next he => cases h; exact ⟨ha, by simpa using he⟩
    · cases h
  · cases h

end AutoSE.Approval
