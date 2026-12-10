/-
A backtracking regular-expression matcher that counts the characters it looks at: the cost model
for scanners that run Python's `re` over text a model wrote (`spec/NFR.md`).

Python's `re` (the `sre` engine) is a backtracking matcher. A greedy `[...]*` takes as many
characters as it can, then hands the rest of the text to the rest of the pattern; when that
fails it gives one character back and tries again. That giving back is where the time goes on
an unlucky pattern: Weideman et al. (CIAA 2016) relate it to ambiguity in the pattern's NFA, and
polynomial ambiguity gives polynomial time, which is what a quadratic scan is.

`run r s k` tries things in that order: it is written in continuation-passing style, as
backtracking matchers are, with `k` the rest of the pattern. One step is one character tested
against a class or a literal, counting the test that finds the end of the text. Every other
piece of bookkeeping (choosing an alternative, entering a lookahead) is free. The intent is that
the counts track `sre`'s work on the same pattern up to a constant factor, and that `sre`'s own
optimisations (literal prefixes, `REPEAT_ONE` peeking at the next literal) change constants,
not the shape of the bound. That is an argument about `sre`, not something proved here: the
differential tests check that this matcher returns what `re` returns, and the timing tests
check the real engine's growth.

The fragment: a character class, a greedy star over a class, a literal, sequence, ordered
alternation, and positive and negative lookahead. That is all `named_files`' patterns use, once
`(?:[\w.-]*/)+` is written as `[\w./\-]*/` (same language, and the same candidate end points in the
same order: each `/` in the run, last first). Lookbehind is not in the fragment; see
`AutoSE.NFR.PathTokens` for why the one lookbehind there needs none.
-/
import AutoSEModel.NFR.Cost

namespace AutoSE.NFR.Backtrack

open AutoSE.NFR

abbrev Str := List Char

/-- A regular expression in the fragment the scanners use. -/
inductive Re where
  /-- One character satisfying `p`. -/
  | cls (p : Char → Bool)
  /-- Greedy `p*`. -/
  | star (p : Char → Bool)
  /-- A literal string. -/
  | lit (w : Str)
  | seq (a b : Re)
  /-- `a|b`, trying `a` first. -/
  | alt (a b : Re)
  /-- `(?=a)`. -/
  | ahead (a : Re)
  /-- `(?!a)`. -/
  | notAhead (a : Re)

/-- The rest of the pattern: given the text left, the text left after the whole match, or
`none` to make the matcher backtrack. -/
abbrev K := Str → Costed (Option Str)

/-- The end of the pattern: the match succeeds here. -/
def accept : K := fun s => ⟨some s, 0⟩

/-- Greedy `p*` followed by `k`: take one more character while `p` holds, and on the way back
out try `k` at each place the star could stop, longest first. -/
def starRun (p : Char → Bool) (k : K) : Str → Costed (Option Str)
  | [] => Costed.charge 1 (k [])
  | c :: cs =>
    if p c then
      match (starRun p k cs).val with
      | some x => ⟨some x, 1 + (starRun p k cs).cost⟩
      | none => Costed.charge (1 + (starRun p k cs).cost) (k (c :: cs))
    else Costed.charge 1 (k (c :: cs))

/-- The literal `w` followed by `k`. -/
def litRun (k : K) : Str → Str → Costed (Option Str)
  | [], s => k s
  | _ :: _, [] => ⟨none, 1⟩
  | w :: ws, c :: cs => if c == w then Costed.charge 1 (litRun k ws cs) else ⟨none, 1⟩

/-- `r` at the start of `s`, followed by `k`. -/
def run : Re → Str → K → Costed (Option Str)
  | .cls _, [], _ => ⟨none, 1⟩
  | .cls p, c :: cs, k => if p c then Costed.charge 1 (k cs) else ⟨none, 1⟩
  | .star p, s, k => starRun p k s
  | .lit w, s, k => litRun k w s
  | .seq a b, s, k => run a s (fun t => run b t k)
  | .alt a b, s, k =>
    match (run a s k).val with
    | some x => ⟨some x, (run a s k).cost⟩
    | none => Costed.charge (run a s k).cost (run b s k)
  | .ahead a, s, k =>
    if (run a s accept).val.isSome then Costed.charge (run a s accept).cost (k s)
    else ⟨none, (run a s accept).cost⟩
  | .notAhead a, s, k =>
    if (run a s accept).val.isSome then ⟨none, (run a s accept).cost⟩
    else Costed.charge (run a s accept).cost (k s)

/-- The text a match took, given the text before it and the text left after it. -/
def taken (s rest : Str) : Str := s.take (s.length - rest.length)

/-- `pattern.match(s)`: the match at the start of `s`, if any. -/
def matchC (r : Re) (s : Str) : Costed (Option Str) :=
  ⟨(run r s accept).val.map (taken s), (run r s accept).cost⟩

/-- `pattern.findall(s)` for a pattern that never matches the empty string: try at each
position; after a match, carry on where it ended, otherwise one character on. (An empty match
is treated as no match; none of the patterns modelled here has one.) `fuel` is `s.length + 1`. -/
def findallAux (r : Re) : Nat → Str → Costed (List Str)
  | 0, _ => ⟨[], 0⟩
  | n + 1, s =>
    match (run r s accept).val with
    | some rest =>
      if rest.length < s.length then
        ⟨taken s rest :: (findallAux r n rest).val,
          (run r s accept).cost + (findallAux r n rest).cost⟩
      else
        match s with
        | [] => ⟨[], (run r s accept).cost⟩
        | _ :: cs => Costed.charge (run r s accept).cost (findallAux r n cs)
    | none =>
      match s with
      | [] => ⟨[], (run r s accept).cost⟩
      | _ :: cs => Costed.charge (run r s accept).cost (findallAux r n cs)

def findall (r : Re) (s : Str) : Costed (List Str) := findallAux r (s.length + 1) s

/-! ## General facts about the cost of a greedy star -/

theorem run_seq (a b : Re) (s : Str) (k : K) : run (.seq a b) s k = run a s (fun t => run b t k) :=
  rfl
theorem run_star (p : Char → Bool) (s : Str) (k : K) : run (.star p) s k = starRun p k s := rfl

/-- A greedy star looks at every character it takes, and at the one that stops it. -/
theorem starRun_cost_ge (p : Char → Bool) (k : K) :
    ∀ s : Str, (s.takeWhile p).length + 1 ≤ (starRun p k s).cost
  | [] => by simp [starRun, Costed.charge]
  | c :: cs => by
    have ih := starRun_cost_ge p k cs
    by_cases hc : p c
    · simp only [starRun, hc, ite_true, List.takeWhile_cons_of_pos hc, List.length_cons]
      split <;> simp [Costed.charge] <;> omega
    · simp [starRun, hc, Costed.charge, List.takeWhile_cons_of_neg hc]

/-- If the rest of the pattern fails wherever the star could stop, the whole fails. -/
theorem starRun_none (p : Char → Bool) (k : K) :
    ∀ s : Str, (∀ i, (k (s.drop i)).val = none) → (starRun p k s).val = none
  | [], h => by simpa [starRun, Costed.charge] using h 0
  | c :: cs, h => by
    have ih := starRun_none p k cs (fun i => by simpa using h (i + 1))
    have h0 : (k (c :: cs)).val = none := by simpa using h 0
    by_cases hc : p c
    · simp only [starRun, hc, ite_true, ih]
      simpa [Costed.charge] using h0
    · simpa [starRun, hc, Costed.charge] using h0

/-- `starBound p B s`: one step for each place the star could stop, plus the bound `B` on the
rest of the pattern from there. -/
def starBound (p : Char → Bool) (B : Str → Nat) : Str → Nat
  | [] => 1 + B []
  | c :: cs => if p c then starBound p B cs + 1 + B (c :: cs) else 1 + B (c :: cs)

/-- A greedy star costs at most `starBound`, whatever the rest of the pattern returns. -/
theorem starRun_le_bound (p : Char → Bool) (k : K) (B : Str → Nat)
    (hB : ∀ t, (k t).cost ≤ B t) : ∀ s, (starRun p k s).cost ≤ starBound p B s
  | [] => by simp [starRun, starBound, Costed.charge]; have := hB []; omega
  | c :: cs => by
    have ih := starRun_le_bound p k B hB cs
    have hk := hB (c :: cs)
    by_cases hc : p c
    · simp only [starRun, starBound, hc, ite_true]
      split <;> simp [Costed.charge] <;> omega
    · simp [starRun, starBound, hc, Costed.charge]; omega

/-- A greedy star whose continuation costs at most `C` when it fails, and at most `C + E` when
it succeeds, costs at most `(characters taken + 1) * (C + 1) + E`: the continuation succeeds at
most once, because the first success ends the match. When the whole fails, no `E`. -/
theorem starRun_le (p : Char → Bool) (k : K) (C E N : Nat)
    (hfail : ∀ t, (k t).val = none → (k t).cost ≤ C)
    (hall : ∀ t, t.length ≤ N → (k t).cost ≤ C + E) :
    ∀ s : Str, s.length ≤ N →
      (starRun p k s).cost ≤ ((s.takeWhile p).length + 1) * (C + 1) + E ∧
      ((starRun p k s).val = none →
        (starRun p k s).cost ≤ ((s.takeWhile p).length + 1) * (C + 1))
  | [], _ => by
    have h1 := hall [] (by simp)
    have h2 := hfail []
    simp only [starRun, Costed.charge, List.takeWhile_nil, List.length_nil]
    constructor
    · omega
    · intro h; have := h2 h; omega
  | c :: cs, hs => by
    have hcs : cs.length ≤ N := by simp at hs; omega
    have ih := starRun_le p k C E N hfail hall cs hcs
    have h1 := hall (c :: cs) hs
    have h2 := hfail (c :: cs)
    by_cases hc : p c
    · simp only [starRun, hc, ite_true, List.takeWhile_cons_of_pos hc, List.length_cons]
      have e : ((cs.takeWhile p).length + 1 + 1) * (C + 1)
          = ((cs.takeWhile p).length + 1) * (C + 1) + (C + 1) := by rw [Nat.add_mul]; omega
      rw [e]
      split
      · rename_i x hx
        simp only [reduceCtorEq, false_implies, and_true]
        omega
      · rename_i hx
        have := ih.2 hx
        simp only [Costed.charge]
        constructor
        · omega
        · intro h; have := h2 h; omega
    · simp only [starRun, hc, Costed.charge, List.takeWhile_cons_of_neg hc, ite_false,
        Bool.false_eq_true, List.length_nil]
      constructor
      · omega
      · intro h; have := h2 h; omega

/-- A single class test costs one step and then the continuation. -/
theorem run_cls_cost (p : Char → Bool) (s : Str) (k : K) :
    (run (.cls p) s k).cost ≤ 1 + (match s with | [] => 0 | _ :: cs => (k cs).cost) := by
  cases s with
  | nil => simp [run]
  | cons c cs => by_cases hc : p c <;> simp [run, hc, Costed.charge]

/-- A literal costs at most its length plus the continuation's cost on what follows it. -/
theorem litRun_cost (k : K) (C : Nat) (hk : ∀ t, (k t).cost ≤ C) :
    ∀ (w s : Str), (litRun k w s).cost ≤ w.length + C
  | [], s => by simp [litRun]; exact hk s
  | _ :: _, [] => by simp [litRun]; omega
  | w :: ws, c :: cs => by
    have ih := litRun_cost k C hk ws cs
    by_cases h : c = w
    · simp [litRun, h, Costed.charge]; omega
    · simp [litRun, h]; omega

end AutoSE.NFR.Backtrack
