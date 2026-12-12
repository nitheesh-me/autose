/-
DR-048 as amended on 2026-12-12 (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq), proved on the model
of `offer_for`, `standing_for` and `allowance_for_rule` (`AutoSEModel.Approval.Offer`): a standing
yes for a command covers that exact command, and a command the shell expands something in is
only once.
-/
import AutoSEModel.Approval.Offer

namespace AutoSE.Approval

open AutoSE.Allowance (normalise onceReason onceGo contexts Ctx Why expands expandsQuoted
  beforeParen)

/-! ## The approved command, and nothing else -/

/-- `standing_for` gives back only an allowance it was handed, and only the call's own offer. -/
theorem standing_is_held_offer (url : Url) (r : Req) (held : List Allow) (a : Allow)
    (h : standingFor url r held = some a) :
    a ∈ held ∧ ∃ rest, offerFor url r = .ok (a :: rest) := by
  unfold standingFor at h
  split at h
  · next a' rest hof =>
    split at h
    · next hc => cases h; exact ⟨List.contains_iff_mem.mp hc, rest, hof⟩
    · cases h
  · cases h

/-- What `offer_for` gives a command it can offer: one allowance, for the normalised text. -/
theorem offer_run_ok (url : Url) (c : String) (every : List Allow)
    (h : offerFor url ⟨"run_command", some c, none⟩ = .ok every) :
    every = [⟨"run_command", norm c⟩] ∧ onceReason c.toList = none := by
  simp only [offerFor, beq_self_eq_true, if_true] at h
  split at h
  · cases h
  · split at h
    · cases h
    · next hw => cases h; exact ⟨rfl, hw⟩

theorem offer_run_ok' (url : Url) (r : Req) (every : List Allow) (ht : r.tool = "run_command")
    (h : offerFor url r = .ok every) :
    ∃ c, r.command = some c ∧ every = [⟨"run_command", norm c⟩] ∧ onceReason c.toList = none := by
  obtain ⟨t, cmd, u⟩ := r
  simp only at ht; subst ht
  cases cmd with
  | none => simp [offerFor] at h
  | some c =>
    have : offerFor url ⟨"run_command", some c, none⟩ = .ok every := by
      simpa [offerFor] using h
    exact ⟨c, rfl, offer_run_ok url c every this⟩

/-- **DR-048.c11.** An allowance only admits the approved command: when `standing_for` answers
a `run_command` call, it answers with an allowance it was given, and that allowance's pattern is
the call's command, normalised. Nothing else about the command may differ. -/
@[dr_claim "DR-048.c11"]
theorem allowance_admits_only_approved (url : Url) (r : Req) (held : List Allow) (a : Allow)
    (ht : r.tool = "run_command") (h : standingFor url r held = some a) :
    a ∈ held ∧ ∃ c, r.command = some c ∧ a.tool = "run_command" ∧
      a.pattern = String.ofList (normalise c.toList) := by
  obtain ⟨hm, rest, hof⟩ := standing_is_held_offer url r held a h
  obtain ⟨c, hc, he, _⟩ := offer_run_ok' url r _ ht hof
  simp at he
  exact ⟨hm, c, hc, by rw [he.1], by rw [he.1]; rfl⟩

/-- The converse: an allowance for the normalised command covers it. -/
theorem approved_is_admitted (url : Url) (c : String) (hs : strip c.toList ≠ [])
    (hw : onceReason c.toList = none) :
    covers url ⟨"run_command", norm c⟩ ⟨"run_command", some c, none⟩ = true := by
  simp [covers, standingFor, offerFor, hs, hw]

/-- The reviewers' commands, under an allowance for a shorter command that shares their first
words: none is covered. -/
example :
    let cov (allowed c : String) : Bool :=
      (standingFor ⟨fun _ => none, fun _ => false⟩ ⟨"run_command", some c, none⟩
        [⟨"run_command", allowed⟩]).isSome
    cov "sort" "sort --out=f a.txt" = false ∧
    cov "git grep" "git grep --open-files='touch m' x" = false ∧
    cov "git fetch" "git fetch --upload-pack='touch m' ." = false ∧
    cov "git clone" "git clone -c core.fsmonitor='touch m' a c" = false ∧
    cov "gh repo view" "gh repo delete x --yes" = false ∧
    cov "! true" "! rm -rf ." = false ∧
    cov "cd" "cd -L && ls -d ." = false ∧
    cov "pytest" "pytest -q" = false ∧
    cov "npm run dev" "npm run dev &" = false ∧
    cov "pip install x" "pip install x 2>&1 | tail -3" = false ∧
    cov "cd app && pytest" "pytest" = false ∧
    cov "pytest -q" "  pytest   -q " = true := by decide +kernel

/-! ## A command that expands something is only once -/

/-- The first expansion `onceGo` finds is real, and when it finds none there is none: no
character in a context where the shell expands it. -/
theorem onceGo_none : ∀ (s : List Char) (ks : List Ctx), onceGo s ks = none →
    ∀ i c k, s[i]? = some c → ks[i]? = some k →
      ¬ ((k = .plain ∧ c ∈ expands) ∨ (k = .dquote ∧ c ∈ expandsQuoted) ∨
         (k = .plain ∧ c ∈ beforeParen ∧ s[i+1]? = some '('))
  | [], _, _, i, c, k, hs, _ => by simp at hs
  | _ :: _, [], _, i, c, k, _, hk => by simp at hk
  | d :: ds, k' :: ks, h, i, c, k, hs, hk => by
    simp only [onceGo] at h
    split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · next h1 h2 h3 =>
          cases i with
          | zero =>
            simp at hs hk; subst hs; subst hk
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2 h3
            intro hx
            rcases hx with ⟨hp, hc⟩ | ⟨hp, hc⟩ | ⟨hp, hc, hn⟩
            · exact h1 ⟨hp, hc⟩
            · exact h3 ⟨hp, hc⟩
            · apply h2; refine ⟨⟨hp, hc⟩, ?_⟩; cases ds <;> simp_all
          | succ j =>
            simp at hs hk
            exact onceGo_none ds ks h j c k hs hk

/-- `offer_for` refuses a command `_once_reason` finds a reason in. -/
theorem once_no_offer (url : Url) (r : Req) (c : String) (w : Why) (ht : r.tool = "run_command")
    (hc : r.command = some c) (hw : onceReason c.toList = some w) :
    ∃ o, offerFor url r = .error o := by
  obtain ⟨t, cmd, u⟩ := r
  simp only at ht hc; subst ht; subst hc
  by_cases hs : strip c.toList = []
  · exact ⟨.noCommand, by simp [offerFor, hs]⟩
  · exact ⟨.command w, by simp [offerFor, hs, hw]⟩

/-- **DR-048.c12.** A command with a shell expansion whose result is not in its text is only
once, and no allowance covers it: when the command has, outside quotes and comments, a character
of `_EXPANDS` or one of `_BEFORE_PAREN` before `(`, or inside double quotes one of
`_EXPANDS_QUOTED`, `offer_for` gives no allowance and `standing_for` none, whatever allowances
are held. -/
@[dr_claim "DR-048.c12"]
theorem expansion_is_only_once (url : Url) (r : Req) (c : String) (ht : r.tool = "run_command")
    (hc : r.command = some c) (i : Nat) (x : Char) (k : Ctx)
    (hx : c.toList[i]? = some x) (hk : (contexts c.toList).1[i]? = some k)
    (he : (k = .plain ∧ x ∈ expands) ∨ (k = .dquote ∧ x ∈ expandsQuoted) ∨
      (k = .plain ∧ x ∈ beforeParen ∧ c.toList[i+1]? = some '(')) :
    (∃ o, offerFor url r = .error o) ∧ ∀ held, standingFor url r held = none := by
  have hw : ∃ w, onceReason c.toList = some w := by
    unfold onceReason
    cases hg : onceGo c.toList (contexts c.toList).1 with
    | some w => exact ⟨w, rfl⟩
    | none => exact absurd he (onceGo_none _ _ hg i x k hx hk)
  obtain ⟨w, hw⟩ := hw
  obtain ⟨o, ho⟩ := once_no_offer url r c w ht hc hw
  exact ⟨⟨o, ho⟩, fun held => by simp [standingFor, ho]⟩

/-- An unclosed quote is only once too, and every refusal of an offer is a refusal of a match. -/
theorem no_offer_no_match (url : Url) (r : Req) (o : Once) (h : offerFor url r = .error o)
    (held : List Allow) : standingFor url r held = none := by
  simp [standingFor, h]

/-- The reviewers' expansions, each found: none can be allowed for the session. -/
example :
    [ "git diff $'--output=f'", "git diff {--output=f,HEAD}", "sort {-o,f} a.txt",
      "find . -name z {-fprint,f}", "find . -name z $'-delete'", "cat .[[:punct:]]/secret.txt",
      "cat .[![:alnum:]]/secret.txt", "cat .[[:print:]]/secret.txt",
      "cd .[[:punct:]] && cat secret.txt", "cat {../,}secret.txt", "cat {src/../..,x}/secret.txt",
      "cat $PWD/../secret.txt", "cat \"$PWD\"/../x", "cat .[.]/x", "ls .?", "cat ~/.ssh/id_rsa",
      "cat a\\ b", "cat <(cat ../x)", "trap 'cmd' EXIT; ls *" ].all
      (fun c => (onceReason c.toList).isSome) = true := by decide +kernel

end AutoSE.Approval
