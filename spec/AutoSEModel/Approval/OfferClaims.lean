/-
DR-048, DR-050, DR-052 and DR-057's re-check, proved on the character-level model of
`offer_for` (`AutoSEModel.Approval.Offer`).
-/
import AutoSEModel.Approval.Offer

namespace AutoSE.Approval

open AutoSE.Allowance (Pattern patternFrom patternFromAux)

/-! ## The chain loop -/

theorem chainGo_ok (ch : Bool) (parts : List Str) (acc ps : List Pattern)
    (h : chainGo ch parts acc = .ok ps) :
    (∀ p ∈ acc, p ∈ ps) ∧
    ∀ part ∈ parts, neutralPart part = true ∨ ∃ q, commandPattern part = .ok q ∧ q ∈ ps := by
  induction parts generalizing acc with
  | nil =>
    simp [chainGo] at h
    subst h
    refine ⟨fun p hp => ?_, by simp⟩
    by_cases ha : acc = [] <;> simp_all
  | cons part rest ih =>
    simp only [chainGo] at h
    by_cases hn : neutralPart part = true
    · simp [hn] at h
      obtain ⟨h1, h2⟩ := ih acc h
      exact ⟨h1, by simp; exact ⟨Or.inl hn, h2⟩⟩
    · simp [hn] at h
      split at h
      · cases h
      · next q hq =>
        obtain ⟨h1, h2⟩ := ih _ h
        refine ⟨fun p hp => h1 p (by split <;> simp_all), ?_⟩
        simp only [List.mem_cons, forall_eq_or_imp]
        refine ⟨Or.inr ⟨q, hq, h1 q (by split <;> simp_all)⟩, h2⟩

theorem chainGo_ok_from (ch : Bool) (parts : List Str) (acc ps : List Pattern)
    (h : chainGo ch parts acc = .ok ps) :
    ∀ q ∈ ps, q ∈ acc ∨ q = ["cd"] ∨
      ∃ part ∈ parts, neutralPart part = false ∧ commandPattern part = .ok q := by
  induction parts generalizing acc with
  | nil =>
    simp [chainGo] at h; subst h
    intro q hq
    by_cases ha : acc = [] <;> simp_all
  | cons part rest ih =>
    simp only [chainGo] at h
    by_cases hn : neutralPart part = true
    · simp [hn] at h
      intro q hq
      rcases ih acc h q hq with h1 | h1 | ⟨p, hp, h3⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨p, by simp [hp], h3⟩)
    · simp [hn] at h
      split at h
      · cases h
      · next found hq =>
        intro q hq'
        rcases ih _ h q hq' with h1 | h1 | ⟨p, hp, h3⟩
        · split at h1
          · exact Or.inl h1
          · simp at h1
            rcases h1 with h1 | h1
            · exact Or.inl h1
            · subst h1; exact Or.inr (Or.inr ⟨part, by simp, by simpa using hn, hq⟩)
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr ⟨p, by simp [hp], h3⟩)

theorem chainGo_err (ch : Bool) (parts : List Str) (acc : List Pattern) (n : Note)
    (h : chainGo ch parts acc = .error n) :
    n.part ∈ parts ∧ neutralPart n.part = false ∧ commandPattern n.part = .error n.why ∧
    n.name = partName n.part ∧ n.chained = ch := by
  induction parts generalizing acc with
  | nil => simp [chainGo] at h
  | cons part rest ih =>
    simp only [chainGo] at h
    by_cases hn : neutralPart part = true
    · simp [hn] at h
      obtain ⟨h1, h2⟩ := ih acc h
      exact ⟨by simp [h1], h2⟩
    · simp [hn] at h
      split at h
      · next why hw =>
        cases h
        exact ⟨by simp, by simpa using hn, hw, rfl, rfl⟩
      · next q hq =>
        obtain ⟨h1, h2⟩ := ih _ h
        exact ⟨by simp [h1], h2⟩

theorem chainGo_fails (ch : Bool) (parts : List Str) (acc : List Pattern) (part : Str) (w : Why)
    (hp : part ∈ parts) (hn : neutralPart part = false) (hc : commandPattern part = .error w) :
    ∃ n, chainGo ch parts acc = .error n := by
  induction parts generalizing acc with
  | nil => simp at hp
  | cons p rest ih =>
    simp only [chainGo]
    simp at hp
    rcases hp with rfl | hp
    · simp [hn, hc]
    · by_cases hpn : neutralPart p = true
      · simp [hpn]; exact ih acc hp
      · simp [hpn]
        split
        · exact ⟨_, rfl⟩
        · exact ih _ hp

theorem chainGo_nodup (ch : Bool) (parts : List Str) (acc ps : List Pattern) (ha : acc.Nodup)
    (h : chainGo ch parts acc = .ok ps) : ps.Nodup := by
  induction parts generalizing acc with
  | nil =>
    simp [chainGo] at h; subst h
    by_cases he : acc = [] <;> simp_all
  | cons part rest ih =>
    simp only [chainGo] at h
    by_cases hn : neutralPart part = true
    · simp [hn] at h; exact ih acc ha h
    · simp [hn] at h
      split at h
      · cases h
      · next q _ =>
        refine ih _ ?_ h
        split
        · exact ha
        · next hq => exact List.nodup_append.mpr ⟨ha, by simp, by simp; intro a ha' he; subst he; exact hq ha'⟩

/-! ## DR-052: a chain is judged part by part -/

/-- **DR-052.c1.** The command is cut at `&&`, `||`, `;` and newlines outside quotes; `cd`
with at most one argument is neutral; every other part has its own pattern, and the chain's
patterns are exactly those. (The cutting itself is checked against Python by the differential
test; here are the DR's own shapes.) -/
@[dr_claim "DR-052.c1"]
theorem chain_judged_part_by_part (c : Str) (ps : List Pattern)
    (h : chainPatterns c = .ok ps) :
    (∀ part ∈ splitChain c, neutralPart part = true ∨
      ∃ q, commandPattern part = .ok q ∧ q ∈ ps) ∧
    (∀ q ∈ ps, q = ["cd"] ∨
      ∃ part ∈ splitChain c, neutralPart part = false ∧ commandPattern part = .ok q) ∧
    splitChain "cd app && python gen_docs.py".toList =
      ["cd app".toList, "python gen_docs.py".toList] ∧
    splitChain "a || b; c\nd".toList = ["a".toList, "b".toList, "c".toList, "d".toList] ∧
    splitChain "echo 'a && b' && echo \"c; d\"".toList =
      ["echo 'a && b'".toList, "echo \"c; d\"".toList] := by
  refine ⟨(chainGo_ok _ _ _ _ h).2, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  intro q hq
  rcases chainGo_ok_from _ _ _ _ h q hq with h1 | h1 | h1
  · simp at h1
  · exact Or.inl h1
  · exact Or.inr h1

/-- `offer_for` on a non-blank command is its chain's patterns, one allowance each. -/
theorem offer_run (url : Url) (c : String) (hs : strip c.toList ≠ []) :
    offerFor url ⟨"run_command", some c, none⟩ =
      match chainPatterns ((backgroundForm c.toList).getD c.toList) with
      | .error n => .error (.chain n)
      | .ok ps => .ok (ps.map (fun p => ⟨"run_command", joinWords p⟩)) := by
  simp only [offerFor, hs, if_true, if_false]
  simp [hs]
  cases chainPatterns ((backgroundForm c.toList).getD c.toList) <;> rfl

/-- **DR-052.c2.** If any part can only be once, the chain can only be once, and the note is
built from a failing part: the part itself, the word it is known by, and why. -/
@[dr_claim "DR-052.c2"]
theorem one_once_part_makes_chain_once (url : Url) (c : String) (hs : strip c.toList ≠ []) :
    let x := (backgroundForm c.toList).getD c.toList
    (∀ part ∈ splitChain x, neutralPart part = false → ∀ w, commandPattern part = .error w →
      ∃ n, offerFor url ⟨"run_command", some c, none⟩ = .error (.chain n)) ∧
    (∀ n, offerFor url ⟨"run_command", some c, none⟩ = .error (.chain n) →
      n.part ∈ splitChain x ∧ neutralPart n.part = false ∧
      commandPattern n.part = .error n.why ∧ n.name = partName n.part) := by
  intro x
  rw [offer_run url c hs]
  constructor
  · intro part hp hn w hw
    obtain ⟨n, hn'⟩ := chainGo_fails (decide ((splitChain x).length > 1)) _ [] part w hp hn hw
    refine ⟨n, ?_⟩
    simp only [chainPatterns]; rw [hn']
  · intro n h
    simp only [chainPatterns] at h
    split at h
    · next n' hn' =>
      cases h
      obtain ⟨a, b, c, d, _⟩ := chainGo_err _ _ _ _ hn'
      exact ⟨a, b, c, d⟩
    · cases h

/-- DR-048.c16: `find` with an action that writes a file (`-fprint`, `-fprint0`, `-fprintf`,
`-fls`), runs or deletes is only once. -/
@[dr_claim "DR-048.c16"]
theorem find_writing_is_once (part : Str) (ws : List String)
    (hs : hasSyntax (withoutOutputShaping part) = false)
    (hw : shlexSplit (withoutOutputShaping part) = some ("find" :: ws))
    (ha : ("find" :: ws).any (· ∈ findActions) = true) :
    commandPattern part = .error .named := by
  have hc : ("find".toList.contains '=' && !"find".startsWith "=") = false := by decide +kernel
  have hf : ("find" == "find" && ("find" :: ws).any (· ∈ findActions)) = true := by
    simpa using ha
  simp only [commandPattern, hs, hw, hc, hf, Bool.false_eq_true, if_false, if_true]

end AutoSE.Approval
