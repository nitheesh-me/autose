/-
DR-007 and DR-066 stated about the `edit_file` model in `AutoSEModel.Tools.Edit`.
-/
import AutoSEModel.Tools.Edit

namespace AutoSE.Tools.Edit
open AutoSE.Tools (matchCount)

theorem shape_array {cap : Option Nat} {es es' : List Entry}
    (h : shape cap (.array es) = .ok es') : es' = es := by
  cases es with
  | nil => simp [shape] at h
  | cons e rest =>
    cases cap with
    | none => simp [shape] at h; exact h.symm
    | some n =>
      simp only [shape] at h
      split at h
      · cases h
      · cases h; rfl

/-- A file `edit_file` can read: the call is `editCore` on its normalised text. -/
theorem editFile_ok {bom : Bool} {o : Text} {cap : Option Nat} {es : List Entry}
    {w : Written} {n : Nat} {sk : List Nat}
    (h : editFile (.file bom (some o)) cap (.array es) = .ok (w, n, sk)) :
    ∃ u, editCore (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o) es = .ok (u, n, sk) ∧
      w = ⟨bom, if isConsistentlyCrlf o then lfToCrlf u else u⟩ := by
  simp only [editFile] at h
  cases hs : shape cap (.array es) with
  | error x => rw [hs] at h; cases h
  | ok es' =>
    rw [hs] at h
    rw [shape_array hs] at h
    simp only at h
    cases hc : editCore (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o) es with
    | error x => rw [hc] at h; cases h
    | ok r =>
      obtain ⟨u, n', sk'⟩ := r
      rw [hc] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨u, rfl, rfl⟩

/-- An `editCore` error is an `edit_file` error, whatever the shape check says. -/
theorem editFile_error {bom : Bool} {o : Text} {cap : Option Nat} {es : List Entry} {x : Err}
    (h : editCore (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o) es = .error x) :
    ∃ y, editFile (.file bom (some o)) cap (.array es) = .error y := by
  simp only [editFile]
  cases hs : shape cap (.array es) with
  | error y => exact ⟨y, rfl⟩
  | ok es' =>
    rw [shape_array hs]
    simp only
    rw [h]
    exact ⟨x, rfl⟩

theorem editCore_fail {c : Text} {crlf : Bool} {es : List Entry}
    (h : ∃ e ∈ es, fails c crlf e = true) : ∃ x, editCore c crlf es = .error x := by
  obtain ⟨x, hx⟩ := planAll_fail es 0 h
  exact ⟨x, by unfold editCore; rw [hx]⟩

theorem editCore_all_noop {c : Text} {crlf : Bool} {es : List Entry}
    (h : ∀ e ∈ es, isNoop c crlf e = true) :
    editCore c crlf es = .error (.noChange (noopIdx c crlf 0 es)
      ((es.filterMap (noopText c crlf)).all fun o => isInfix o c)) := by
  have hnf : ∀ e ∈ es, fails c crlf e = false := by
    intro e he; have := h e he; unfold isNoop at this; unfold fails
    split at this <;> simp_all
  obtain ⟨p, s, hp⟩ := planAll_of_no_fail (c := c) (crlf := crlf) es 0 hnf
  obtain ⟨h1, h2, h3, _, _⟩ := planAll_ok es 0 p s hp
  have hF : es.filterMap (edS c crlf) = [] := by
    rw [List.filterMap_eq_nil_iff]; intro e he; have := h e he
    unfold isNoop at this; unfold edS; split at this <;> simp_all
  rw [hF] at h1
  have hp0 : p = [] := List.map_eq_nil_iff.mp h1
  subst hp0
  unfold editCore; rw [hp]
  simp only [List.isEmpty_nil, if_true, h2, ← h3, List.all_map]
  rfl

theorem lfToCrlf_head (t : Text) : (lfToCrlf t).head? ≠ some '\n' := by
  cases t with
  | nil => simp [lfToCrlf]
  | cons c t =>
    by_cases h : c = '\n'
    · subst h; simp [lfToCrlf]
    · rw [lfToCrlf.eq_2 c t (by simpa using h)]; simpa using h

theorem dropCrlf_cons (c : Char) (X : Text) (h : c ≠ '\r' ∨ X.head? ≠ some '\n') :
    dropCrlf (c :: X) = c :: dropCrlf X := by
  apply dropCrlf.eq_2
  intro rest hc hx
  subst hc; subst hx
  simp at h

/-- Dropping every CRLF of an LF→CRLF text drops exactly its LFs. -/
theorem dropCrlf_lfToCrlf : ∀ s : Text, dropCrlf (lfToCrlf s) = s.filter (· != '\n')
  | [] => by simp [lfToCrlf, dropCrlf]
  | c :: t => by
    by_cases h : c = '\n'
    · subst h; simp [lfToCrlf, dropCrlf, dropCrlf_lfToCrlf t]
    · rw [lfToCrlf.eq_2 c t (by simpa using h),
        dropCrlf_cons c _ (Or.inr (lfToCrlf_head t)), dropCrlf_lfToCrlf t]
      simp [h]

theorem replace_self (s old : Text) (k : Nat) (h : old.isPrefixOf (s.drop k) = true) :
    s.take k ++ old ++ s.drop (k + old.length) = s := by
  obtain ⟨rest, hr⟩ := List.isPrefixOf_iff_prefix.mp h
  have h1 : (s.drop k).drop old.length = rest := by rw [← hr]; simp
  have : s.drop (k + old.length) = rest := by rw [← h1, List.drop_drop]
  rw [this, List.append_assoc, hr, List.take_append_drop]

/-! ## Claims -/

/-- DR-007: the target is resolved through the workspace's boundary check first; a path that
escapes it is refused before anything is read or written. -/
@[dr_claim "DR-007.c2"]
theorem escape_refused (cap : Option Nat) (edits : EditsArg) :
    editFile .escape cap edits = .error .escape := rfl

/-- DR-007 (as amended by DR-066): an empty `old_str`, an `old_str` that is missing or
ambiguous, a batch of nothing but no-ops, and overlapping ranges each reject the whole call, so
nothing is written; a call that succeeds has planned ranges that are pairwise disjoint. -/
@[dr_claim "DR-007.c4"]
theorem rejects_whole_batch (bom : Bool) (o : Text) (cap : Option Nat) (es : List Entry) :
    ((∃ new, Entry.pair [] new ∈ es) →
        ∃ x, editFile (.file bom (some o)) cap (.array es) = .error x) ∧
    ((∃ old new, Entry.pair old new ∈ es ∧ norm (isConsistentlyCrlf o) old ≠ [] ∧
        norm (isConsistentlyCrlf o) old ≠ norm (isConsistentlyCrlf o) new ∧
        matchCount (norm (isConsistentlyCrlf o) o) (norm (isConsistentlyCrlf o) old) ≠ 1) →
        ∃ x, editFile (.file bom (some o)) cap (.array es) = .error x) ∧
    ((∀ e ∈ es, isNoop (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o) e = true) →
        ∃ x, editFile (.file bom (some o)) cap (.array es) = .error x) ∧
    (∀ w n sk, editFile (.file bom (some o)) cap (.array es) = .ok (w, n, sk) →
        ∃ l : List S, l.Perm (es.filterMap (edS (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o)))
          ∧ l.Pairwise (fun a b => a.2.1 ≤ b.1)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨new, hm⟩
    obtain ⟨x, hx⟩ := editCore_fail
      (c := norm (isConsistentlyCrlf o) o) (crlf := isConsistentlyCrlf o) ⟨_, hm, by
        cases isConsistentlyCrlf o <;> simp [fails, step, norm, crlfToLf]⟩
    exact editFile_error hx
  · rintro ⟨old, new, hm, hne, hnn, hc⟩
    obtain ⟨x, hx⟩ := editCore_fail
      (c := norm (isConsistentlyCrlf o) o) (crlf := isConsistentlyCrlf o) ⟨_, hm, by
        have hne' : (norm (isConsistentlyCrlf o) old).isEmpty = false := by
          cases hx : norm (isConsistentlyCrlf o) old with
          | nil => exact absurd hx hne
          | cons _ _ => rfl
        unfold fails step
        by_cases h0 : matchCount (norm (isConsistentlyCrlf o) o) (norm (isConsistentlyCrlf o) old) = 0
        · simp [hne', hnn, h0]
        · have : matchCount (norm (isConsistentlyCrlf o) o) (norm (isConsistentlyCrlf o) old) > 1 := by
            omega
          simp [hne', hnn, h0, this]⟩
    exact editFile_error hx
  · intro h
    exact editFile_error (editCore_all_noop h)
  · intro w n sk h
    obtain ⟨u, hu, _⟩ := editFile_ok h
    obtain ⟨_, _, _, _, hc1, _, _⟩ := editCore_ok hu
    exact ⟨_, List.mergeSort_perm _ _, hc1⟩

/-- DR-007: the result does not depend on the order the edits are listed in. -/
@[dr_claim "DR-007.c5"]
theorem order_independent (bom : Bool) (o : Text) (cap : Option Nat) (es₁ es₂ : List Entry)
    (hp : es₁.Perm es₂) (w₁ w₂ : Written) (n₁ n₂ : Nat) (sk₁ sk₂ : List Nat)
    (h₁ : editFile (.file bom (some o)) cap (.array es₁) = .ok (w₁, n₁, sk₁))
    (h₂ : editFile (.file bom (some o)) cap (.array es₂) = .ok (w₂, n₂, sk₂)) :
    w₁ = w₂ ∧ n₁ = n₂ := by
  obtain ⟨u₁, hu₁, rfl⟩ := editFile_ok h₁
  obtain ⟨u₂, hu₂, rfl⟩ := editFile_ok h₂
  obtain ⟨_, e₁, n₁e, _, _, s₁, _⟩ := editCore_ok hu₁
  obtain ⟨_, e₂, n₂e, _, _, s₂, _⟩ := editCore_ok hu₂
  have hF := hp.filterMap (edS (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o))
  have hperm := ((List.mergeSort_perm _ byStartS).trans hF).trans
    (List.mergeSort_perm _ byStartS).symm
  have heq := List.Perm.eq_of_pairwise (le := fun (a b : S) => a.1 < b.1)
    (fun a b _ _ hab hba => absurd (Nat.lt_trans hab hba) (Nat.lt_irrefl _)) s₁ s₂ hperm
  refine ⟨?_, ?_⟩
  · rw [e₁, e₂, heq]
  · rw [n₁e, n₂e]; exact hF.length_eq

/-- DR-007: a BOM is written back when it was there, and a consistently-CRLF file is written
with no bare LF. -/
@[dr_claim "DR-007.c6"]
theorem encoding_preserved (bom : Bool) (o : Text) (cap : Option Nat) (es : List Entry)
    (w : Written) (n : Nat) (sk : List Nat)
    (h : editFile (.file bom (some o)) cap (.array es) = .ok (w, n, sk)) :
    w.bom = bom ∧ (isConsistentlyCrlf o = true → (dropCrlf w.text).contains '\n' = false) := by
  obtain ⟨u, _, rfl⟩ := editFile_ok h
  refine ⟨rfl, fun hc => ?_⟩
  simp only [hc, if_true, dropCrlf_lfToCrlf]
  simp [List.contains_iff_mem, List.mem_filter]

/-- DR-007: one write per successful call, reporting how many blocks changed (at least one). -/
@[dr_claim "DR-007.c7"]
theorem writes_once_and_counts (bom : Bool) (o : Text) (cap : Option Nat) (es : List Entry)
    (w : Written) (n : Nat) (sk : List Nat)
    (h : editFile (.file bom (some o)) cap (.array es) = .ok (w, n, sk)) :
    n = (es.filterMap (edS (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o))).length ∧
      0 < n := by
  obtain ⟨u, hu, _⟩ := editFile_ok h
  obtain ⟨hne, _, hn, _⟩ := editCore_ok hu
  refine ⟨hn, ?_⟩
  rw [hn]; exact List.length_pos_iff.mpr hne

theorem filter_noop_plan (c : Text) (crlf : Bool) : ∀ es : List Entry,
    (es.filter fun e => !isNoop c crlf e).filterMap (edS c crlf) = es.filterMap (edS c crlf)
  | [] => rfl
  | e :: es => by
    have ih := filter_noop_plan c crlf es
    by_cases h : isNoop c crlf e = true
    · have hn : edS c crlf e = none := by
        unfold isNoop at h; unfold edS; split at h <;> simp_all
      simp [List.filter_cons, h, hn, ih]
    · simp [List.filter_cons, h, List.filterMap_cons, ih]

theorem noopIdx_filter (c : Text) (crlf : Bool) : ∀ (es : List Entry) (i : Nat),
    noopIdx c crlf i (es.filter fun e => !isNoop c crlf e) = []
  | [], _ => rfl
  | e :: es, i => by
    by_cases h : isNoop c crlf e = true
    · simp [List.filter_cons, h, noopIdx_filter c crlf es i]
    · simp [List.filter_cons, h, noopIdx, noopIdx_filter c crlf es (i + 1)]

/-- DR-066: a no-op entry is skipped and named; the rest are applied exactly as without it. -/
@[dr_claim "DR-066.c1"]
theorem noop_skipped (c : Text) (crlf : Bool) (es : List Entry) (u : Text) (n : Nat)
    (sk : List Nat) (h : editCore c crlf es = .ok (u, n, sk)) :
    sk = noopIdx c crlf 0 es ∧
      editCore c crlf (es.filter fun e => !isNoop c crlf e) = .ok (u, n, []) := by
  obtain ⟨_, _, _, hsk, _, _, hf⟩ := editCore_ok h
  refine ⟨hsk, ?_⟩
  have := editCore_same_plan (es' := es.filter fun e => !isNoop c crlf e) h
    (fun e he => hf e (List.mem_filter.mp he).1) (filter_noop_plan c crlf es)
  rwa [noopIdx_filter] at this

/-- DR-066: a batch of nothing but no-ops is still an error. -/
@[dr_claim "DR-066.c2"]
theorem all_noop_error (bom : Bool) (o : Text) (cap : Option Nat) (es : List Entry)
    (h : ∀ e ∈ es, isNoop (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o) e = true) :
    ∃ x, editFile (.file bom (some o)) cap (.array es) = .error x :=
  editFile_error (editCore_all_noop h)

/-- DR-066: that error says whether the text is already in the file. -/
@[dr_claim "DR-066.c3"]
theorem noop_error_says_present (c : Text) (crlf : Bool) (es : List Entry)
    (h : ∀ e ∈ es, isNoop c crlf e = true) :
    ∃ b, editCore c crlf es = .error (.noChange (noopIdx c crlf 0 es) b) ∧
      (b = true ↔ ∀ o ∈ es.filterMap (noopText c crlf), isInfix o c = true) :=
  ⟨_, editCore_all_noop h, by
    simp only [List.all_eq_true, List.mem_filterMap]⟩

/-- DR-066: any other problem in any entry still rejects the whole batch. -/
@[dr_claim "DR-066.c4"]
theorem other_problem_rejects (bom : Bool) (o : Text) (cap : Option Nat) (es : List Entry)
    (h : ∃ e ∈ es, fails (norm (isConsistentlyCrlf o) o) (isConsistentlyCrlf o) e = true) :
    ∃ x, editFile (.file bom (some o)) cap (.array es) = .error x := by
  obtain ⟨x, hx⟩ := editCore_fail h
  exact editFile_error hx

/-- DR-066: skipping a no-op gives what applying it would (replacing a text by itself where it
occurs is the identity), and every other entry is applied in full. -/
@[dr_claim "DR-066.c5"]
theorem noop_is_identity (c : Text) (crlf : Bool) (es : List Entry) (u : Text) (n : Nat)
    (sk : List Nat) (h : editCore c crlf es = .ok (u, n, sk)) :
    editCore c crlf (es.filter fun e => !isNoop c crlf e) = .ok (u, n, []) ∧
      ∀ (s old : Text) (k : Nat), old.isPrefixOf (s.drop k) = true →
        applyOneS s (k, k + old.length, old) = s :=
  ⟨(noop_skipped c crlf es u n sk h).2, fun s old k hk => replace_self s old k hk⟩

/-- DR-066, in general: adding no-op entries to a batch that succeeds leaves its result as it
was, wherever they sit and whether or not their text is in the file; they are only named as
skipped. The converse of `noop_skipped`. -/
@[dr_claim "DR-066.c6"]
theorem noops_never_checked (c : Text) (crlf : Bool) (es : List Entry) (u : Text) (n : Nat)
    (h : editCore c crlf (es.filter fun e => !isNoop c crlf e) = .ok (u, n, [])) :
    editCore c crlf es = .ok (u, n, noopIdx c crlf 0 es) := by
  obtain ⟨_, _, _, _, _, _, hf⟩ := editCore_ok h
  refine editCore_same_plan h (fun e he => ?_) (filter_noop_plan c crlf es).symm
  by_cases hn : isNoop c crlf e = true
  · unfold isNoop at hn; unfold fails
    split at hn <;> simp_all
  · exact hf e (List.mem_filter.mpr ⟨he, by simpa using hn⟩)

/-- DR-066: a no-op entry whose text is not in the file goes unreported (an instance of
`noops_never_checked`). -/
theorem absent_noop_unreported :
    (editCore "a\n".toList false
      [.pair "zzz".toList "zzz".toList, .pair "a".toList "b".toList]).toOption =
      some ("b\n".toList, 1, [0]) := by decide +kernel

/-- DR-066: what the all-no-op error tells the model. With the text in the file: the edit is
already done, go on, or send a `new_str` that differs; without it: the text is not there, send
a `new_str` that differs. -/
@[dr_claim "DR-066.c7"]
theorem noop_error_wording (sk : List Nat) (path : String) :
    ∃ subject : String,
      noChangeMessage sk path true = "Error: " ++ subject ++
        " identical, and that text is already in " ++ path ++ ". If that is the result you " ++
        "want, the edit is already done: do not send it again, and go on to your next step. " ++
        "If you meant to change it, send a new_str that differs." ∧
      noChangeMessage sk path false = "Error: " ++ subject ++
        " identical, and that text is not in " ++ path ++ ". If you meant to change " ++
        "something, send a new_str that differs." := by
  refine ⟨noChangeSubject sk, ?_, ?_⟩ <;> simp [noChangeMessage, String.append_assoc, toString]

end AutoSE.Tools.Edit
