/-
The cost of finding path tokens in a plan (`path_tokens`, `src/logic/workflows/named_files.py`,
DR-069), on the backtracking cost model of `AutoSE.NFR.Backtrack`.

The text is a plan a model wrote, so its length and shape are not ours to choose. Two scans:

* `oldPattern`, `[\w./\-]*\w\.\w+` run with `findall` over the whole text, as before #118: on a
  run of `n` word characters with no `.` it fails at every position, and each failure first
  takes the rest of the run, then gives it back one character at a time. `old_scan_quadratic`
  proves at least `n * (n + 1) / 2` steps on `n` letters, and `old_scan_not_linear` that no
  bound `c * |text| + d` holds.
* `pathTokensC`, the scan #118 put in its place: find each maximal run of path characters with
  `[\w./\-]+`, then match `_PATH_LIKE` once at the start of that run. `path_tokens_linear` proves
  at most `154 * |text| + 1` steps for every text. The constant is loose (each run pays up to 132
  steps for trying the thirteen known names); what matters is that it does not grow with the text.

The patterns are transcribed from the Python by hand. `tests/model/test_nfr_path_tokens.py`
checks that this engine, run on these transcriptions, returns what Python's `re` returns, and
`tests/test_nfr_timing.py` times the real `path_tokens` on the inputs that were slow before.
-/
import AutoSEModel.NFR.Backtrack
import AutoSEModel.Pipeline.Inputs

namespace AutoSE.NFR.PathTokens

open AutoSE.NFR AutoSE.NFR.Backtrack
open AutoSE.Pipeline.Inputs (isW isPathChar)

/-! ## The patterns -/

def isSlash (c : Char) : Bool := c == '/'
def isDot (c : Char) : Bool := c == '.'
/-- `[\w.\-]`: a path character other than `/`. -/
def isSegChar (c : Char) : Bool := isW c || c == '.' || c == '-'
/-- `[\w\-]`. -/
def isWordOrDash (c : Char) : Bool := isW c || c == '-'
/-- `[\w/\-]`. -/
def isNameEnd (c : Char) : Bool := isW c || c == '/' || c == '-'

/-- `[\w./\-]*\w\.\w+`: a name with an extension. Before #118 this was all of `_PATH_LIKE`; after,
it is its second alternative. -/
def extPattern : Re :=
  .seq (.star isPathChar) (.seq (.cls isW) (.seq (.cls isDot) (.seq (.cls isW) (.star isW))))

/-- Before #118, `_PATH_LIKE`, run with `findall` over the whole text. -/
def oldPattern : Re := extPattern

/-- `(?:[\w.\-]*/)+(?![\w.\-]*/)(?=[\w\-])[\w.\-]*\w`, with the repeated group written as
`[\w./\-]*/` (see `AutoSE.NFR.Backtrack`): a path with a directory. -/
def dirPattern : Re :=
  .seq (.star isPathChar) (.seq (.cls isSlash)
    (.seq (.notAhead (.seq (.star isSegChar) (.cls isSlash)))
      (.seq (.ahead (.cls isWordOrDash)) (.seq (.star isSegChar) (.cls isW)))))

/-- `_KNOWN_NAMES`, in order. -/
def knownNames : List Str :=
  ["Makefile", "makefile", "GNUmakefile", "Dockerfile", "Containerfile", "Justfile", "justfile",
   "Procfile", "Gemfile", "Rakefile", "Jenkinsfile", "Vagrantfile", "Pipfile"].map String.toList

/-- `w₁|w₂|…|wₙ`, tried in order; the empty alternation never matches. -/
def alts : List Str → Re
  | [] => .cls (fun _ => false)
  | w :: ws => .alt (.lit w) (alts ws)

/-- `(?<![\w./\-])(?:Makefile|…)(?![\w/\-])`. `path_tokens` matches at the start of a string
that is one whole run, where the lookbehind always holds, so it is left out. -/
def namePattern : Re := .seq (alts knownNames) (.notAhead (.cls isNameEnd))

/-- After #118, `_PATH_LIKE`: the three alternatives, in order. -/
def newPattern : Re := .alt dirPattern (.alt extPattern namePattern)

/-- `_RUN`, `[\w./\-]+`. -/
def runPattern : Re := .seq (.cls isPathChar) (.star isPathChar)

/-- `path_tokens(text)` with its cost: `for run in _RUN.finditer(text): _PATH_LIKE.match(run)`.
`fuel` is `text.length + 1`. -/
def pathTokensCAux : Nat → Str → Costed (List Str)
  | 0, _ => ⟨[], 0⟩
  | n + 1, s =>
    match (run runPattern s accept).val with
    | some rest =>
      if rest.length < s.length then
        ⟨(matchC newPattern (taken s rest)).val.toList ++ (pathTokensCAux n rest).val,
          (run runPattern s accept).cost + (matchC newPattern (taken s rest)).cost
            + (pathTokensCAux n rest).cost⟩
      -- Never reached: `[\w./\-]+` takes at least one character.
      else ⟨[], (run runPattern s accept).cost⟩
    | none =>
      match s with
      | [] => ⟨[], (run runPattern s accept).cost⟩
      | _ :: cs => Costed.charge (run runPattern s accept).cost (pathTokensCAux n cs)

@[py_mirror "logic.workflows.named_files.path_tokens"]
def pathTokensC (text : Str) : Costed (List Str) := pathTokensCAux (text.length + 1) text

/-! ## Before #118: quadratic -/

theorem replicate_a_isPath : isPathChar 'a' = true := by decide
theorem replicate_a_isW : isW 'a' = true := by decide

/-- After the star, `\w\.\w+` never matches inside a run of `a`s: there is no `.`. -/
theorem ext_tail_fails (m : Nat) :
    (run (.seq (.cls isW) (.seq (.cls isDot) (.seq (.cls isW) (.star isW))))
      (List.replicate m 'a') accept).val = none := by
  match m with
  | 0 => rfl
  | 1 => simp [run, List.replicate, replicate_a_isW, Costed.charge]
  | m + 2 =>
    simp [run, List.replicate, replicate_a_isW, Costed.charge, isDot]

/-- Each attempt on `n` letters fails, after at least `n + 1` steps. -/
theorem old_attempt (n : Nat) :
    (run oldPattern (List.replicate n 'a') accept).val = none ∧
    n + 1 ≤ (run oldPattern (List.replicate n 'a') accept).cost := by
  constructor
  · show (starRun isPathChar _ _).val = none
    apply starRun_none
    intro i
    rw [List.drop_replicate]
    exact ext_tail_fails _
  · have h := starRun_cost_ge isPathChar
      (fun t => run (.seq (.cls isW) (.seq (.cls isDot) (.seq (.cls isW) (.star isW)))) t accept)
      (List.replicate n 'a')
    have e : (List.replicate n 'a').takeWhile isPathChar = List.replicate n 'a' := by
      rw [List.takeWhile_replicate, replicate_a_isPath]; rfl
    rw [e, List.length_replicate] at h
    exact h

theorem old_scan_quadratic_aux :
    ∀ (n fuel : Nat), n < fuel →
      n * (n + 1) ≤ 2 * (findallAux oldPattern fuel (List.replicate n 'a')).cost
  | 0, _, _ => by simp
  | n + 1, fuel + 1, h => by
    have ih := old_scan_quadratic_aux n fuel (by omega)
    have ⟨hv, hc⟩ := old_attempt (n + 1)
    rw [List.replicate_succ] at hv hc ⊢
    simp only [findallAux, hv, Costed.charge]
    have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega
    rw [e]; omega

/-- Before #118: scanning `n` letters with no `.` takes at least `n * (n + 1) / 2` steps. -/
theorem old_scan_quadratic (n : Nat) :
    n * (n + 1) ≤ 2 * (findall oldPattern (List.replicate n 'a')).cost := by
  unfold findall
  exact old_scan_quadratic_aux n _ (by simp)

/-- Before #118 no linear bound holds: for any `c` and `d`, `2 * (c + d + 1)` letters take more
than `c * n + d` steps. This is how the cost model would have flagged the old pattern. -/
theorem old_scan_not_linear :
    ¬ ∃ c d : Nat, ∀ s : Str, (findall oldPattern s).cost ≤ c * s.length + d := by
  intro ⟨c, d, h⟩
  let n := 2 * (c + d + 1)
  have h1 := old_scan_quadratic n
  have h2 := h (List.replicate n 'a')
  rw [List.length_replicate] at h2
  have h3 : n * (2 * c + 2 * d + 2) ≤ n * (n + 1) := Nat.mul_le_mul_left _ (by omega)
  have e : n * (2 * c + 2 * d + 2) = 2 * (c * n) + 2 * (d * n) + 2 * n := by
    simp only [Nat.mul_add, Nat.mul_comm n c, Nat.mul_comm n d, Nat.mul_left_comm n 2]; omega
  have hd : d ≤ d * n := Nat.le_mul_of_pos_right d (by omega)
  omega

/-! ## After #118: linear -/

theorem tw_le (p : Char → Bool) (l : Str) : (l.takeWhile p).length ≤ l.length :=
  (List.takeWhile_prefix p).length_le

/-- A greedy star with nothing after it takes everything it can, in one step a character. -/
theorem starRun_accept (p : Char → Bool) :
    ∀ s : Str, starRun p accept s = ⟨some (s.dropWhile p), (s.takeWhile p).length + 1⟩
  | [] => rfl
  | c :: cs => by
    by_cases hc : p c
    · simp [starRun, hc, starRun_accept p cs, List.dropWhile_cons_of_pos hc,
        List.takeWhile_cons_of_pos hc]; omega
    · simp [starRun, hc, accept, Costed.charge, List.dropWhile_cons_of_neg hc,
        List.takeWhile_cons_of_neg hc]

/-- `\w\.\w+` after the star: at most 3 steps when it fails, and at most `3 + |t|` in all. -/
theorem ext_tail_cost (t : Str) :
    let r := run (.seq (.cls isW) (.seq (.cls isDot) (.seq (.cls isW) (.star isW)))) t accept
    (r.val = none → r.cost ≤ 3) ∧ r.cost ≤ 3 + t.length := by
  match t with
  | [] => simp [run]
  | [a] => by_cases ha : isW a <;> simp [run, ha, Costed.charge]
  | [a, b] =>
    by_cases ha : isW a <;> by_cases hb : isDot b <;> simp [run, ha, hb, Costed.charge]
  | a :: b :: e :: es =>
    by_cases ha : isW a <;> by_cases hb : isDot b <;> by_cases he : isW e <;>
      simp [run, ha, hb, he, Costed.charge, starRun_accept] <;>
      (have := tw_le isW es; omega)

/-- The extension alternative on `r` costs at most `5 * |r| + 5`. -/
theorem ext_cost (r : Str) : (run extPattern r accept).cost ≤ 5 * r.length + 5 := by
  have h := (starRun_le isPathChar
    (fun t => run (.seq (.cls isW) (.seq (.cls isDot) (.seq (.cls isW) (.star isW)))) t accept)
    3 (r.length + 1) r.length (fun t => (ext_tail_cost t).1)
    (fun t ht => by have := (ext_tail_cost t).2; omega) r (Nat.le_refl _)).1
  have := tw_le isPathChar r
  show (starRun _ _ _).cost ≤ _
  omega

/-- The length of the part of `u` before its next `/` (or other non-`[\w.\-]` character). -/
def seg (u : Str) : Nat := (u.takeWhile isSegChar).length

/-- One class test followed by nothing costs one step. -/
theorem cls_accept_cost (p : Char → Bool) (t : Str) : (run (.cls p) t accept).cost ≤ 1 := by
  have := run_cls_cost p t accept
  cases t <;> simp_all [accept]

/-- `[\w.\-]*` followed by one class test costs at most `2 * seg u + 2`. -/
theorem seg_star_cost (q : Char → Bool) (u : Str) :
    (starRun isSegChar (fun t => run (.cls q) t accept) u).cost ≤ 2 * seg u + 2 := by
  have h := (starRun_le isSegChar (fun t => run (.cls q) t accept) 1 0 u.length
    (fun t _ => by have := cls_accept_cost q t; omega)
    (fun t _ => by have := cls_accept_cost q t; omega) u (Nat.le_refl _)).1
  unfold seg; omega

/-- After the directory star stops at a place `t`: one step if `t` does not start with `/`,
otherwise at most `4 * seg + 6`, the lookaheads and the last part only reading up to the next
`/`. -/
def dirBound (t : Str) : Nat :=
  match t with
  | '/' :: u => 4 * seg u + 6
  | _ => 1

theorem dir_tail_cost (t : Str) :
    (run (.seq (.cls isSlash)
      (.seq (.notAhead (.seq (.star isSegChar) (.cls isSlash)))
        (.seq (.ahead (.cls isWordOrDash)) (.seq (.star isSegChar) (.cls isW))))) t accept).cost
      ≤ dirBound t := by
  match t with
  | [] => simp [run, dirBound]
  | c :: u =>
    by_cases hc : c = '/'
    · subst hc
      have h1 := seg_star_cost isSlash u
      have h2 := seg_star_cost isW u
      have h3 := cls_accept_cost isWordOrDash u
      simp only [run, isSlash, beq_self_eq_true, ite_true, Costed.charge, dirBound]
      by_cases hA : (starRun isSegChar (fun t => run (Re.cls isSlash) t accept) u).val.isSome
      · simp only [hA, ite_true]; omega
      · by_cases hB : (run (Re.cls isWordOrDash) u accept).val.isSome
        · simp only [hA, hB, ite_true, Bool.false_eq_true, ite_false]; omega
        · simp only [hA, hB, Bool.false_eq_true, ite_false]; omega
    · have hb : dirBound (c :: u) = 1 := by unfold dirBound; split <;> simp_all
      simp [run, isSlash, hc, hb]

theorem isSegChar_of_path (c : Char) (hp : isPathChar c = true) (hs : c ≠ '/') :
    isSegChar c = true := by
  simp only [isPathChar, isSegChar, Bool.or_eq_true, beq_iff_eq] at hp ⊢
  rcases hp with ((h | h) | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact absurd h hs
  · exact Or.inr h

theorem not_path_not_seg (c : Char) (hp : isPathChar c = false) : isSegChar c = false := by
  simp only [isPathChar, isSegChar, Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq] at hp ⊢
  exact ⟨⟨hp.1.1.1, hp.1.1.2⟩, hp.2⟩

/-- The sum over the directory star's stopping places is linear: the parts read after each `/`
do not overlap. -/
theorem dir_starBound (s : Str) :
    starBound isPathChar dirBound s + 4 * seg s ≤ 7 * s.length + 2 := by
  induction s with
  | nil => simp [starBound, dirBound, seg]
  | cons c cs ih =>
    by_cases hp : isPathChar c
    · by_cases hs : c = '/'
      · subst hs
        have : seg ('/' :: cs) = 0 := by
          simp [seg, List.takeWhile_cons_of_neg (p := isSegChar) (a := '/') (by decide)]
        simp only [starBound, hp, ite_true, dirBound, this, List.length_cons]
        omega
      · have hseg := isSegChar_of_path c hp hs
        have e : seg (c :: cs) = seg cs + 1 := by
          simp [seg, List.takeWhile_cons_of_pos hseg]
        have hb : dirBound (c :: cs) = 1 := by unfold dirBound; split <;> simp_all
        simp only [starBound, hp, ite_true, hb, e, List.length_cons]
        omega
    · have hs' : isSegChar c = false := not_path_not_seg c (by simpa using hp)
      have e : seg (c :: cs) = 0 := by
        simp [seg, List.takeWhile_cons_of_neg (p := isSegChar) (a := c) (by simp [hs'])]
      have hs : c ≠ '/' := by intro h; subst h; simp [isPathChar] at hp
      have hb : dirBound (c :: cs) = 1 := by unfold dirBound; split <;> simp_all
      simp [starBound, hp, hb, e]

/-- The directory alternative on `r` costs at most `7 * |r| + 2`. -/
theorem dir_cost (r : Str) : (run dirPattern r accept).cost ≤ 7 * r.length + 2 := by
  have h := starRun_le_bound isPathChar _ dirBound dir_tail_cost r
  have := dir_starBound r
  show (starRun _ _ _).cost ≤ _
  omega

theorem alt_cost (a b : Re) (s : Str) (k : K) :
    (run (.alt a b) s k).cost ≤ (run a s k).cost + (run b s k).cost := by
  simp only [run]
  split <;> simp [Costed.charge]

/-- The known names: each costs at most its length and the one-step lookahead after it. -/
theorem alts_cost (k : K) (hk : ∀ t, (k t).cost ≤ 1) :
    ∀ (ws : List Str) (s : Str), (run (alts ws) s k).cost ≤ (ws.map (·.length + 1)).sum + 1
  | [], s => by cases s <;> simp [alts, run]
  | w :: ws, s => by
    have h1 := alt_cost (.lit w) (alts ws) s k
    have h2 := litRun_cost k 1 hk w s
    have ih := alts_cost k hk ws s
    have e : (run (.lit w) s k).cost = (litRun k w s).cost := rfl
    show (run (.alt (.lit w) (alts ws)) s k).cost ≤ _
    simp only [List.map_cons, List.sum_cons]
    omega

theorem name_cost (r : Str) : (run namePattern r accept).cost ≤ 132 := by
  have hk : ∀ t, (run (.notAhead (.cls isNameEnd)) t accept).cost ≤ 1 := by
    intro t
    have := cls_accept_cost isNameEnd t
    simp only [run]
    split <;> simp_all [Costed.charge, accept]
  have h := alts_cost _ hk knownNames r
  have e : (knownNames.map (·.length + 1)).sum + 1 = 132 := by decide
  show (run (alts knownNames) r _).cost ≤ 132
  omega

/-- `_PATH_LIKE.match` on one run of length `L` costs at most `12 * L + 139`. -/
theorem match_cost (r : Str) : (matchC newPattern r).cost ≤ 12 * r.length + 139 := by
  have h1 := alt_cost dirPattern (.alt extPattern namePattern) r accept
  have h2 := alt_cost extPattern namePattern r accept
  have := dir_cost r
  have := ext_cost r
  have := name_cost r
  show (run newPattern r accept).cost ≤ _
  unfold newPattern
  omega

/-- `[\w./\-]+` at the start of the text. -/
theorem run_runPattern (c : Char) (cs : Str) :
    run runPattern (c :: cs) accept =
      if isPathChar c then ⟨some (cs.dropWhile isPathChar), (cs.takeWhile isPathChar).length + 2⟩
      else ⟨none, 1⟩ := by
  by_cases hc : isPathChar c
  · simp [runPattern, run, hc, Costed.charge, starRun_accept]; omega
  · simp [runPattern, run, hc]

theorem path_tokens_aux_linear :
    ∀ (fuel : Nat) (s : Str), s.length < fuel → (pathTokensCAux fuel s).cost ≤ 154 * s.length + 1
  | 0, _, h => by omega
  | fuel + 1, [], _ => by simp [pathTokensCAux, runPattern, run]
  | fuel + 1, c :: cs, h => by
    have hl : cs.length < fuel := by simp at h; omega
    rw [pathTokensCAux, run_runPattern]
    by_cases hc : isPathChar c
    · simp only [hc, ite_true]
      have hsplit := List.takeWhile_append_dropWhile (p := isPathChar) (l := cs)
      have hlen : (cs.takeWhile isPathChar).length + (cs.dropWhile isPathChar).length
          = cs.length := by rw [← List.length_append, hsplit]
      have hlt : (cs.dropWhile isPathChar).length < (c :: cs).length := by
        simp only [List.length_cons]; omega
      simp only [hlt, ite_true]
      have ih := path_tokens_aux_linear fuel (cs.dropWhile isPathChar) (by omega)
      have hm := match_cost (taken (c :: cs) (cs.dropWhile isPathChar))
      have ht : (taken (c :: cs) (cs.dropWhile isPathChar)).length
          ≤ (cs.takeWhile isPathChar).length + 1 := by
        simp only [taken, List.length_take, List.length_cons]; omega
      simp only [List.length_cons]
      omega
    · simp only [hc, Bool.false_eq_true, ite_false, Costed.charge, List.length_cons]
      have ih := path_tokens_aux_linear fuel cs hl
      omega

/-- DR-069 (amended, Discussion #143): "Finding the path-like tokens takes time proportional to
the length of the plan and the ledger: each run of path characters is read a bounded number of
times." After #118, the costed model of `path_tokens` takes at most `154 * |text| + 1` steps on
every text: each character is looked at a bounded number of times, however the text is shaped. -/
@[dr_claim "DR-069.c5"]
theorem path_tokens_linear (text : Str) : (pathTokensC text).cost ≤ 154 * text.length + 1 :=
  path_tokens_aux_linear _ text (Nat.lt_succ_self _)

/-- Two numbers from the table in spec/NFR.md: the old and the new scan on 800 letters. -/
theorem old_vs_new_800_letters :
    (findall oldPattern (List.replicate 800 'a')).cost = 962802 ∧
    (pathTokensC (List.replicate 800 'a')).cost = 4820 := by decide +kernel

end AutoSE.NFR.PathTokens
