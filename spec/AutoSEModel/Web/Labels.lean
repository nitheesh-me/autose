/-
DR-063.c6, the clause left open: "no decision-record number on a label". A follow-up's label is
`_shorten(_without_record_numbers(label), 56)` (`src/logic/followups.py`, `_pick`), and the
clause holds when no `\bDR-\d+` match (`_RECORD_NUMBER`) survives that pipeline. The mirrors
are the Session cluster's (`AutoSE.Session.FollowUps`): `withoutRecordNumbers`, `shorten`,
`hasRec` (`_RECORD_NUMBER.search`), `cleanLabel`, `pick`, `suggest`. Nothing here re-mirrors
them; this file only proves the clause about them, for every string.

The argument. Substitution leaves no match: a match is replaced by "the decision record", which
holds no `D` and ends in a word character, and a kept `D` cannot start a new match because what
follows it is either kept as it was or begins with `t`. Collapsing whitespace makes none: each
word is a run of the substituted text after a non-word character, and a match never spans a
space. Shortening keeps a prefix and adds `…`, and a prefix of a match-free text is match-free.
-/
import AutoSEModel.Trace
import AutoSEModel.Session.FollowUps
import AutoSEModel.Py.AsciiLemmas

namespace AutoSE.Web.Labels

open AutoSE.Session.FollowUps

/-! ### `recLen`: when a match starts here -/

theorem recLen_some {p : Bool} {s : List Char} {n : Nat} (h : recLen p s = some n) :
    ∃ d rest, s = 'D' :: 'R' :: '-' :: d :: rest ∧ p = false ∧ isDecimal d = true ∧ n ≥ 1 := by
  unfold recLen at h
  split at h
  · rename_i d rest
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
      simp only [Option.some.injEq] at h
      exact ⟨d, rest, rfl, hc.1, hc.2, by omega⟩
    · simp at h
  · simp at h

theorem recLen_isSome {p : Bool} {s : List Char} (h : (recLen p s).isSome = true) :
    ∃ d rest, s = 'D' :: 'R' :: '-' :: d :: rest ∧ p = false ∧ isDecimal d = true := by
  cases e : recLen p s with
  | none => simp [e] at h
  | some n =>
    obtain ⟨d, rest, hs, hp, hd, _⟩ := recLen_some e
    exact ⟨d, rest, hs, hp, hd⟩

theorem recLen_match (d : Char) (rest : List Char) (hd : isDecimal d = true) :
    (recLen false ('D' :: 'R' :: '-' :: d :: rest)).isSome = true := by
  simp [recLen, hd]

theorem recLen_none_of_ne {p : Bool} {c : Char} {s : List Char} (h : c ≠ 'D') :
    recLen p (c :: s) = none := by
  cases e : recLen p (c :: s) with
  | none => rfl
  | some n =>
    obtain ⟨_, _, hs, _⟩ := recLen_some e
    simp only [List.cons.injEq] at hs
    exact absurd hs.1 h

theorem hasRec_cons_ne {p : Bool} {c : Char} {s : List Char} (h : c ≠ 'D') :
    hasRec p (c :: s) = hasRec (isWord c) s := by
  simp [hasRec, recLen_none_of_ne h]

theorem recLen_true (s : List Char) : recLen true s = none := by
  cases e : recLen true s with
  | none => rfl
  | some n =>
    obtain ⟨_, _, _, hp, _⟩ := recLen_some e
    cases hp

/-- A match is four characters `D`, `R`, `-`, digit; a character that is none of those cannot
be inside one, so the text splits there. -/
theorem hasRec_split (w : Char) (h1 : w ≠ 'D') (h2 : w ≠ 'R') (h3 : w ≠ '-')
    (h4 : isDecimal w = false) :
    ∀ (p : Bool) (a b : List Char), hasRec p (a ++ w :: b) = (hasRec p a || hasRec (isWord w) b)
  | p, [], b => by simp [hasRec_cons_ne h1, hasRec]
  | p, c :: a, b => by
    have ih := hasRec_split w h1 h2 h3 h4 (isWord c) a b
    have key : (recLen p (c :: (a ++ w :: b))).isSome = (recLen p (c :: a)).isSome := by
      cases e1 : (recLen p (c :: (a ++ w :: b))).isSome <;>
        cases e2 : (recLen p (c :: a)).isSome
      · rfl
      · obtain ⟨d, rest, hs, hp, hd⟩ := recLen_isSome e2
        simp only [List.cons.injEq] at hs
        obtain ⟨rfl, rfl, rfl⟩ := hs
        subst hp
        have := recLen_match d (rest ++ w :: b) hd
        simp [this] at e1
      · obtain ⟨d, rest, hs, hp, hd⟩ := recLen_isSome e1
        simp only [List.cons.injEq] at hs
        obtain ⟨rfl, hs⟩ := hs
        subst hp
        match a, hs with
        | [], hs => simp at hs; exact absurd hs.1 h2
        | [_], hs => simp at hs; exact absurd hs.2.1 h3
        | [_, _], hs => simp at hs; rw [← hs.2.2.1] at hd; simp [h4] at hd
        | x :: y :: z :: r, hs =>
          simp only [List.cons_append, List.cons.injEq] at hs
          obtain ⟨rfl, rfl, rfl, _⟩ := hs
          have := recLen_match z r hd
          simp [this] at e2
      · rfl
    simp only [List.cons_append, hasRec, key, ih, Bool.or_assoc]

theorem hasRec_prefix : ∀ (p : Bool) (a b : List Char), hasRec p (a ++ b) = false →
    hasRec p a = false
  | _, [], _, _ => rfl
  | p, c :: a, b, h => by
    simp only [List.cons_append, hasRec, Bool.or_eq_false_iff] at h ⊢
    refine ⟨?_, hasRec_prefix _ a b h.2⟩
    cases e : (recLen p (c :: a)).isSome
    · rfl
    · obtain ⟨d, rest, hs, hp, hd⟩ := recLen_isSome e
      rw [← List.cons_append, hs, hp] at h
      have := recLen_match d (rest ++ b) hd
      simp [this] at h

/-! ### Substitution leaves no match -/

theorem subRec_nil : ∀ (f : Nat) (p : Bool), subRec f p [] = []
  | 0, _ => rfl
  | _ + 1, _ => rfl

/-- After a word character nothing matches, so the character is kept. -/
theorem subRec_true_cons (f : Nat) (x : Char) (xs : List Char) :
    ∃ g, subRec f true (x :: xs) = x :: subRec g (isWord x) xs := by
  cases f with
  | zero => exact ⟨0, rfl⟩
  | succ f => exact ⟨f, by simp [subRec, recLen_true]⟩

theorem recordWords_head : recordWords.head? = some 't' := rfl

/-- What substitution puts first is what was there, or the `t` of "the decision record". -/
theorem subRec_head : ∀ (f : Nat) (p : Bool) (s : List Char),
    (subRec f p s).head? = s.head? ∨ (subRec f p s).head? = some 't'
  | 0, _, _ => Or.inl rfl
  | _ + 1, _, [] => Or.inl rfl
  | f + 1, p, c :: cs => by
    simp only [subRec]
    split
    · exact Or.inr (by simp [recordWords])
    · exact Or.inl rfl

theorem hasRec_recordWords (p : Bool) (x : List Char) :
    hasRec p (recordWords ++ x) = hasRec true x := by
  have hd : Py.Str.isalnumChar 'd' = true := by decide +kernel
  simp [recordWords, hasRec_cons_ne, isWord, hd]

theorem hasRec_subRec : ∀ (f : Nat) (p : Bool) (s : List Char), s.length < f →
    hasRec p (subRec f p s) = false
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | f + 1, p, [], _ => by simp [subRec, hasRec]
  | f + 1, p, c :: cs, hl => by
    simp only [subRec]
    split
    · rename_i n hn
      obtain ⟨_, _, _, _, _, hn1⟩ := recLen_some hn
      rw [hasRec_recordWords]
      apply hasRec_subRec
      simp only [List.length_drop, List.length_cons] at hl ⊢
      omega
    · rename_i hn
      have ih := hasRec_subRec f (isWord c) cs (by simp at hl; omega)
      simp only [hasRec, ih, Bool.or_false]
      cases e : (recLen p (c :: subRec f (isWord c) cs)).isSome
      · rfl
      · exfalso
        obtain ⟨d, rest, hs, hp, hd⟩ := recLen_isSome e
        simp only [List.cons.injEq] at hs
        obtain ⟨rfl, hs⟩ := hs
        subst hp
        have hw : isWord 'D' = true := by decide +kernel
        rw [hw] at hs
        match cs, hs with
        | [], hs => rw [subRec_nil] at hs; cases hs
        | x :: xs, hs =>
          obtain ⟨g, hg⟩ := subRec_true_cons f x xs
          rw [hg] at hs
          simp only [List.cons.injEq] at hs
          obtain ⟨rfl, hs⟩ := hs
          have hw' : isWord 'R' = true := by decide +kernel
          rw [hw'] at hs
          match xs, hs with
          | [], hs => rw [subRec_nil] at hs; cases hs
          | y :: ys, hs =>
            obtain ⟨g', hg'⟩ := subRec_true_cons g y ys
            rw [hg'] at hs
            simp only [List.cons.injEq] at hs
            obtain ⟨rfl, hs⟩ := hs
            have hw'' : isWord '-' = false := by decide +kernel
            rw [hw''] at hs
            have hh := subRec_head g' false ys
            rw [hs] at hh
            rcases hh with hh | hh
            · match ys, hh with
              | z :: zs, hh =>
                simp only [List.head?_cons, Option.some.injEq] at hh
                subst hh
                have := recLen_match d zs hd
                simp [hn] at this
            · simp only [List.head?_cons, Option.some.injEq] at hh
              subst hh
              revert hd; decide +kernel

theorem hasRec_withoutRecordNumbers (s : List Char) :
    hasRec false (withoutRecordNumbers s) = false :=
  hasRec_subRec _ _ _ (Nat.lt_succ_self _)

/-! ### Collapsing whitespace makes no match -/

theorem isWs_blocks {c : Char} (h : isWs c = true) :
    c ≠ 'D' ∧ c ≠ 'R' ∧ c ≠ '-' ∧ isDecimal c = false ∧ isWord c = false := by
  obtain ⟨h1, h2, _, h4, h5, h6⟩ := Py.Str.space_blocks c h
  exact ⟨h4, h5, h6, h2, by simp [isWord, h1]; exact fun e => by subst e; revert h; decide⟩

theorem words_clean : ∀ (s cur : List Char), hasRec false (cur.reverse ++ s) = false →
    ∀ w ∈ words s cur, hasRec false w = false
  | [], cur, h, w, hw => by
    simp only [List.append_nil] at h
    simp only [words] at hw
    split at hw
    · simp at hw
    · simp only [List.mem_singleton] at hw
      exact hw ▸ h
  | c :: cs, cur, h, w, hw => by
    simp only [words] at hw
    split at hw
    · rename_i hc
      obtain ⟨h1, h2, h3, h4, h5⟩ := isWs_blocks hc
      rw [hasRec_split c h1 h2 h3 h4, h5, Bool.or_eq_false_iff] at h
      have ih := words_clean cs [] (by simpa using h.2)
      split at hw
      · exact ih w hw
      · simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · exact h.1
        · exact ih w hw
    · exact words_clean cs (c :: cur) (by simpa using h) w hw

theorem intercalate_clean : ∀ (ws : List (List Char)), (∀ w ∈ ws, hasRec false w = false) →
    hasRec false (List.intercalate [' '] ws) = false
  | [], _ => rfl
  | [w], h => by simpa using h w (by simp)
  | w :: v :: rest, h => by
    rw [List.intercalate_cons_cons, List.append_assoc, List.singleton_append,
      hasRec_split ' ' (by decide) (by decide) (by decide) (by decide)]
    have ih := intercalate_clean (v :: rest) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hs : Py.Str.isalnumChar ' ' = false := by decide +kernel
    simp [h w (by simp), ih, isWord, hs]

theorem hasRec_joinWords (s : List Char) (h : hasRec false s = false) :
    hasRec false (joinWords s) = false :=
  intercalate_clean _ (words_clean s [] (by simpa using h))

/-! ### Shortening keeps a prefix -/

theorem stripEnd_prefix (cs s : List Char) : ∃ t, s = stripEnd cs s ++ t := by
  refine ⟨(s.reverse.takeWhile (fun c => cs.contains c)).reverse, ?_⟩
  have h := List.takeWhile_append_dropWhile (p := fun c => cs.contains c) (l := s.reverse)
  simp only [stripEnd]
  calc s = s.reverse.reverse := by simp
    _ = (s.reverse.takeWhile (fun c => cs.contains c) ++
          s.reverse.dropWhile (fun c => cs.contains c)).reverse := by rw [h]
    _ = _ := List.reverse_append ..

theorem hasRec_shorten (text : List Char) (limit : Nat) (h : hasRec false text = false) :
    hasRec false (shorten text limit) = false := by
  have hf := hasRec_joinWords text h
  unfold shorten
  simp only
  split
  · exact hf
  · rw [hasRec_split '…' (by decide) (by decide) (by decide) (by decide), Bool.or_eq_false_iff]
    refine ⟨?_, rfl⟩
    have hcut : hasRec false ((joinWords text).take (limit - 1)) = false :=
      hasRec_prefix _ _ _ (by rw [List.take_append_drop]; exact hf)
    generalize (joinWords text).take (limit - 1) = cut at hcut
    have hcut' : hasRec false (if (cut.drop (limit / 2)).contains ' ' then
        (match lastSpace cut with | some i => cut.take i | none => cut) else cut) = false := by
      split
      · split
        · exact hasRec_prefix _ _ _ (by rw [List.take_append_drop]; exact hcut)
        · exact hcut
      · exact hcut
    generalize (if (cut.drop (limit / 2)).contains ' ' then
        (match lastSpace cut with | some i => cut.take i | none => cut) else cut) = c at hcut'
    obtain ⟨t, ht⟩ := stripEnd_prefix " ,;:.-—–".toList c
    exact hasRec_prefix _ _ t (ht ▸ hcut')

/-- The pipeline `_pick` puts every label through leaves no `DR-<digits>` match, whatever the
rule's label was. -/
theorem cleanLabel_no_record (l : String) : hasRec false (cleanLabel l) = false :=
  hasRec_shorten _ _ (hasRec_withoutRecordNumbers _)

/-- DR-063.c6, whole: never more than three, no repeats, no empty label or request (DR-063.c11),
no decision-record number on a label (`_RECORD_NUMBER` finds nothing in any label), and the
request is never rewritten (DR-063.c12). -/
@[dr_claim "DR-063.c6"]
theorem follow_ups_bounded_clean (t : TurnF) :
    (suggest t).length ≤ 3 ∧ (∀ o ∈ suggest t, o.1 ≠ "" ∧ o.2 ≠ "") ∧
    (suggest t).Pairwise (fun a b => lower a.1.toList ≠ lower b.1.toList ∧
      lower a.2.toList ≠ lower b.2.toList) ∧
    (∀ o ∈ suggest t, hasRec false o.1.toList = false) ∧
    (∀ o ∈ suggest t, ∃ c ∈ afterAStop t ++ unmetRequirements t ++ afterChanges t ++
      afterAnAnswer t, o.2 = String.ofList (strip c.2.toList) ∧
        o.1 = String.ofList (cleanLabel c.1)) := by
  obtain ⟨h1, h2, h3⟩ := at_most_three_distinct_nonempty t
  refine ⟨h1, h2, h3, ?_, request_never_rewritten t⟩
  intro o ho
  obtain ⟨c, _, _, e⟩ := request_never_rewritten t o ho
  rw [e, String.toList_ofList]
  exact cleanLabel_no_record c.1

end AutoSE.Web.Labels
