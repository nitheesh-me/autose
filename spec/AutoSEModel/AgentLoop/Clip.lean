/-
The reason row under a discarded reply (DR-039): `_clip_at_word` and the row
`ActivityIndicator._on_tool_call_malformed` prints (`src/tui/activity.py`).

Text is a list of characters. The width of a string in terminal cells (`rich.cells.cell_len`) is
an oracle `len`; the theorems need only that it is `0` on the empty string, that a longer string
is never narrower than its prefix (`Mono`), and that appending "…" adds at most one cell (`Ell`).
`richCells` below is rich's own scan (rich 15: a zero-width joiner hides the next character, and
VS16 widens a preceding narrow-to-wide character) over a table of the characters the differential
test draws; it satisfies all three (`richCells_mono`, `richCells_ell`).

The row's text is the reason or the message with whitespace runs already folded to one space
(`" ".join(...split())`), so the only space is `' '`.
-/
import AutoSEModel.Trace

namespace AutoSE.AgentLoop.Clip

/-! ### Cell widths -/

/-- `get_character_cell_size` on the test alphabet: zero-width joiner, VS16 and the combining
acute accent take no cell; CJK and emoji take two; everything else one. -/
def charCells (c : Char) : Nat :=
  if c = '‍' ∨ c = '️' ∨ c = '́' then 0
  else if c = '中' ∨ c = '文' ∨ c = '👍' ∨ c = '😀' then 2
  else 1

/-- `cell_table.narrow_to_wide`, on the test alphabet. -/
def narrowToWide (c : Char) : Bool := c = '❤' || c = '#'

/-- What VS16 adds: one cell when the last measured character is narrow-to-wide. -/
def vs16 : Option Char → Nat
  | some c => if narrowToWide c then 1 else 0
  | none => 0

/-- `rich.cells._cell_len`'s scan: `last` is `last_measured_character`, and `skip` says a
zero-width joiner just came, so this character is skipped (`index += 1` twice). VS16 adds
`vs16 last` and forgets `last`; a character of non-zero width is counted and remembered. -/
def scan : List Char → Option Char → Bool → Nat
  | [], _, _ => 0
  | _ :: rest, last, true => scan rest last false
  | c :: rest, last, false =>
    if c = '‍' then scan rest last true
    else if c = '️' then vs16 last + scan rest none false
    else if charCells c = 0 then scan rest last false else charCells c + scan rest (some c) false

/-- `rich.cells.cell_len`, on the test alphabet. -/
def richCells (s : List Char) : Nat := scan s none false

theorem vs_ne_zwj : ('\uFE0F' : Char) = '\u200D' ↔ False := by decide

theorem scan_mono : ∀ (p q : List Char) (last : Option Char) (skip : Bool),
    scan p last skip ≤ scan (p ++ q) last skip := by
  intro p
  induction p with
  | nil => intro q last skip; simp [scan]
  | cons c rest ih =>
    intro q last skip
    cases skip with
    | true => simp only [List.cons_append, scan]; exact ih q last false
    | false =>
      simp only [List.cons_append, scan]
      by_cases h1 : c = '‍'
      · simp only [h1, ↓reduceIte]; exact ih q last true
      · by_cases h2 : c = '️'
        · simp only [h2, vs_ne_zwj, ↓reduceIte]; have := ih q none false; omega
        · simp only [h1, h2, ↓reduceIte]
          split
          · exact ih q last false
          · have := ih q (some c) false; omega

theorem scan_ell : ∀ (p : List Char) (last : Option Char) (skip : Bool),
    scan (p ++ ['…']) last skip ≤ scan p last skip + 1 := by
  intro p
  induction p with
  | nil => intro last skip; cases skip <;> simp [scan, charCells]
  | cons c rest ih =>
    intro last skip
    cases skip with
    | true => simp only [List.cons_append, scan]; exact ih last false
    | false =>
      simp only [List.cons_append, scan]
      by_cases h1 : c = '‍'
      · simp only [h1, ↓reduceIte]; exact ih last true
      · by_cases h2 : c = '️'
        · simp only [h2, vs_ne_zwj, ↓reduceIte]; have := ih none false; omega
        · simp only [h1, h2, ↓reduceIte]
          split
          · exact ih last false
          · have := ih (some c) false; omega

/-- A cell width that never shrinks as a string grows. -/
def Mono (len : List Char → Nat) : Prop := ∀ p q, len p ≤ len (p ++ q)

/-- A cell width under which "…" adds at most one cell. -/
def Ell (len : List Char → Nat) : Prop := ∀ p, len (p ++ ['…']) ≤ len p + 1

theorem richCells_mono : Mono richCells := fun p q => scan_mono p q none false
theorem richCells_ell : Ell richCells := fun p => scan_ell p none false
theorem richCells_nil : richCells [] = 0 := rfl

/-! ### `_clip_at_word` -/

/-- The `for char in text` loop: add characters while the cut still fits `room`. -/
def greedy (len : List Char → Nat) (room : Nat) : List Char → List Char → List Char
  | acc, [] => acc
  | acc, c :: cs => if len (acc ++ [c]) > room then acc else greedy len room (acc ++ [c]) cs

/-- What `rstrip(" ,;:")` strips. -/
def stripped (c : Char) : Bool := c == ' ' || c == ',' || c == ';' || c == ':'

/-- `rstrip(" ,;:")`. -/
def rstripP (cs : List Char) : List Char := (cs.reverse.dropWhile stripped).reverse

/-- Where the word that position `i` falls in starts: after the last space before `i`
(`cut.rfind(" ") + 1`, for the cut `text[:i]`). -/
def wordStart (text : List Char) (i : Nat) : Nat :=
  i - ((text.take i).reverse.takeWhile (· != ' ')).length

/-- The word position `i` falls in: from `wordStart` to the next space. -/
def wordAt (text : List Char) (i : Nat) : List Char :=
  (text.drop (wordStart text i)).takeWhile (· != ' ')

/-- `_clip_at_word(text, width)`. -/
@[py_mirror "tui.activity._clip_at_word"]
def clip (len : List Char → Nat) (text : List Char) (width : Nat) : List Char :=
  if len text ≤ width then text else
  let room := max 1 (width - 1)
  let cut := greedy len room [] text
  let cut :=
    if (text.drop cut.length).head? != some ' ' then
      let start := cut.length - (cut.reverse.takeWhile (· != ' ')).length
      let word := (text.drop start).takeWhile (· != ' ')
      if start > 0 && len word ≤ width / 2 then cut.take (start - 1) else cut
    else cut
  rstripP cut ++ ['…']

/-- `" ".join(s.split())`, on the ASCII whitespace the differential tests draw from. -/
def fold (s : List Char) : List Char :=
  " ".toList.intercalate ((s.splitOn ' ').flatMap (·.splitOn '\t') |>.flatMap (·.splitOn '\n')
    |>.filter (· ≠ []))

/-- Which text the reason row shows: the event's `reason` (words for the person) when it has
any, otherwise the runtime's own error, the event's message. -/
@[py_mirror "tui.activity.ActivityIndicator._on_tool_call_malformed"]
def pickWhy (reason message : List Char) : List Char :=
  if (fold reason).isEmpty then fold message else fold reason

/-- The reason row: four spaces, then the reason cut to the row's width less four, the row being
at most 200 cells, one less than the terminal, at least 8, and never wider than the terminal
(#208); on a terminal too narrow for two cells after the indent there is no row (`[]`). -/
@[py_mirror "tui.activity.ActivityIndicator._on_tool_call_malformed"]
def reasonRow (len : List Char → Nat) (consoleWidth : Nat) (why : List Char) : List Char :=
  let width := max (min 8 consoleWidth) (min (consoleWidth - 1) 200)
  if width - 4 < 2 then [] else "    ".toList ++ clip len why (width - 4)

/-- Before #208: the row was never narrower than 8 cells. -/
def reasonRowBefore (len : List Char → Nat) (consoleWidth : Nat) (why : List Char) : List Char :=
  let width := max 8 (min (consoleWidth - 1) 200)
  "    ".toList ++ clip len why (width - 4)

/-! ### Proofs -/

theorem greedy_spec (len : List Char → Nat) (room : Nat) :
    ∀ (rest acc : List Char), len acc ≤ room → ∃ k,
      greedy len room acc rest = acc ++ rest.take k ∧ len (greedy len room acc rest) ≤ room ∧
      ∀ c, (rest.drop k).head? = some c → len (greedy len room acc rest ++ [c]) > room := by
  intro rest
  induction rest with
  | nil => intro acc h; exact ⟨0, by simp [greedy], by simpa [greedy] using h, by simp⟩
  | cons c cs ih =>
    intro acc h
    by_cases hc : len (acc ++ [c]) > room
    · refine ⟨0, by simp [greedy, hc], by simpa [greedy, hc] using h, ?_⟩
      intro c' hc'; simp at hc'; subst hc'; simp [greedy, hc]
    · obtain ⟨k, e, hl, hm⟩ := ih (acc ++ [c]) (by omega)
      have g : greedy len room acc (c :: cs) = greedy len room (acc ++ [c]) cs := by
        simp [greedy, hc]
      refine ⟨k + 1, by rw [g, e]; simp, by rw [g]; exact hl, ?_⟩
      intro c' hc'; rw [g]; exact hm c' (by simpa using hc')

theorem rstripP_prefix (cs : List Char) : rstripP cs <+: cs := by
  unfold rstripP
  conv => rhs; rw [← List.reverse_reverse cs, ← List.takeWhile_append_dropWhile (p := stripped)
    (l := cs.reverse)]
  rw [List.reverse_append]
  exact List.prefix_append _ _

theorem len_prefix (len : List Char → Nat) (hm : Mono len) {p q : List Char} (h : p <+: q) :
    len p ≤ len q := by
  obtain ⟨t, rfl⟩ := h; exact hm p t

/-- `_clip_at_word` keeps to `width` cells, for a width of at least 2 (the row's call passes at
least 4). -/
theorem clip_fits (len : List Char → Nat) (hm : Mono len) (he : Ell len) (h0 : len [] = 0)
    (text : List Char) (width : Nat) (hw : 2 ≤ width) : len (clip len text width) ≤ width := by
  unfold clip
  split
  · assumption
  · obtain ⟨k, e, hl, -⟩ := greedy_spec len (max 1 (width - 1)) text [] (by omega)
    simp only [List.nil_append] at e
    have hcut : ∀ q, q <+: greedy len (max 1 (width - 1)) [] text →
        len (rstripP q ++ ['…']) ≤ width := by
      intro q hq
      have h1 := len_prefix len hm ((rstripP_prefix q).trans hq)
      have h2 := he (rstripP q)
      omega
    simp only
    split
    · split
      · exact hcut _ (List.take_prefix _ _)
      · exact hcut _ (List.prefix_refl _)
    · exact hcut _ (List.prefix_refl _)

theorem takeWhile_reverse_split (l : List Char) (h : (l.reverse.takeWhile (· != ' ')).length < l.length) :
    ∃ D T, l = D ++ ' ' :: T ∧ (l.reverse.takeWhile (· != ' ')).length = T.length := by
  have hs := List.takeWhile_append_dropWhile (p := (· != ' ')) (l := l.reverse)
  cases hd : l.reverse.dropWhile (· != ' ') with
  | nil =>
    rw [hd, List.append_nil] at hs
    have := congrArg List.length hs; simp at this; omega
  | cons x D =>
    have hx := List.head_dropWhile_not (· != ' ') (l := l.reverse) (by simp [hd])
    simp only [hd, List.head_cons] at hx
    have hx' : x = ' ' := by simpa using hx
    subst hx'
    refine ⟨D.reverse, (l.reverse.takeWhile (· != ' ')).reverse, ?_, by simp⟩
    rw [hd] at hs
    have := congrArg List.reverse hs
    simp only [List.reverse_append, List.reverse_cons, List.reverse_reverse] at this
    rw [List.append_assoc, List.singleton_append] at this
    exact this.symm

theorem all_of_takeWhile_full (p : Char → Bool) :
    ∀ l : List Char, l.length ≤ (l.takeWhile p).length → ∀ x ∈ l, p x = true
  | [] => by simp
  | a :: l => by
    rw [List.takeWhile_cons]
    split
    · rename_i ha
      intro h x hx
      simp only [List.length_cons] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ha
      · exact all_of_takeWhile_full p l (by omega) x hx
    · intro h; simp at h

/-- DR-039 `_clip_at_word`: the text is kept whole when it fits, or else it is a prefix `q` of
it, with trailing " ,;:" stripped and "…" put after, where the cut either falls at a space
(at a word) or inside a word longer than half the width. -/
theorem clip_at_word (len : List Char → Nat) (hm : Mono len) (h0 : len [] = 0)
    (text : List Char) (width : Nat) (hw : 2 ≤ width) :
    clip len text width = text ∨ ∃ q, q <+: text ∧ clip len text width = rstripP q ++ ['…'] ∧
      ((text.drop q.length).head? = some ' ' ∨ width / 2 < len (wordAt text q.length)) := by
  unfold clip
  split
  · exact Or.inl rfl
  · rename_i hlong
    right
    obtain ⟨k, e, hl, hmax⟩ := greedy_spec len (max 1 (width - 1)) text [] (by omega)
    simp only [List.nil_append] at e
    generalize hg : greedy len (max 1 (width - 1)) [] text = cut at e hl hmax
    subst e
    have hk : k < text.length := by
      apply Nat.lt_of_not_le
      intro hk'
      rw [List.take_of_length_le hk'] at hl
      omega
    have hlen : (text.take k).length = k := by simp; omega
    simp only [hg, hlen]
    by_cases hsp : (text.drop k).head? = some ' '
    · refine ⟨text.take k, List.take_prefix _ _, ?_, Or.inl (by rw [hlen]; exact hsp)⟩
      have : ((text.drop k).head? != some ' ') = false := by simp [hsp]
      simp only [this]; rfl
    · have hne : ((text.drop k).head? != some ' ') = true := by simpa using hsp
      simp only [hne, ↓reduceIte]
      have hws : wordStart text k =
          k - ((text.take k).reverse.takeWhile (· != ' ')).length := by
        unfold wordStart; rfl
      by_cases hb : (k - ((text.take k).reverse.takeWhile (· != ' ')).length > 0 &&
          decide (len ((text.drop (k - ((text.take k).reverse.takeWhile (· != ' ')).length)).takeWhile
            (· != ' ')) ≤ width / 2)) = true
      · simp only [hb, ↓reduceIte]
        refine ⟨(text.take k).take (k - ((text.take k).reverse.takeWhile (· != ' ')).length - 1),
          (List.take_prefix _ _).trans (List.take_prefix _ _), rfl, Or.inl ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
        obtain ⟨D, T, hDT, hT⟩ := takeWhile_reverse_split (text.take k) (by rw [hlen]; omega)
        have hD : D.length = k - ((text.take k).reverse.takeWhile (· != ' ')).length - 1 := by
          have := congrArg List.length hDT; simp at this; omega
        have htk : text = text.take k ++ text.drop k := (List.take_append_drop k text).symm
        rw [← hD]
        have : (text.take k).take D.length = D := by rw [hDT]; simp
        rw [this]
        conv => lhs; rw [htk, hDT]
        simp
      · simp only [Bool.not_eq_true] at hb
        simp only [hb]
        refine ⟨text.take k, List.take_prefix _ _, rfl, Or.inr ?_⟩
        rw [hlen]
        unfold wordAt
        rw [hws]
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Nat.not_le] at hb
        rcases hb with hz | hbig
        · -- no space in the cut: the word runs from the start through the next character
          have hz' : k - ((text.take k).reverse.takeWhile (· != ' ')).length = 0 := by
            omega
          rw [hz', List.drop_zero]
          obtain ⟨c, hc⟩ : ∃ c, (text.drop k).head? = some c := by
            cases h : text.drop k with
            | nil => have := congrArg List.length h; simp at this; omega
            | cons c _ => exact ⟨c, rfl⟩
          have hcne : c ≠ ' ' := fun h => hsp (h ▸ hc)
          have hall : ∀ x ∈ text.take k, (x != ' ') = true := by
            have := all_of_takeWhile_full (· != ' ') (text.take k).reverse (by
              rw [List.length_reverse, hlen]; omega)
            intro x hx; exact this x (List.mem_reverse.mpr hx)
          have hpre : text.take k ++ [c] <+: text.takeWhile (· != ' ') := by
            have htk : text = text.take k ++ text.drop k := (List.take_append_drop k text).symm
            obtain ⟨rest, hr⟩ : ∃ rest, text.drop k = c :: rest := by
              cases h : text.drop k with
              | nil => simp [h] at hc
              | cons c' r => simp [h] at hc; exact ⟨r, by rw [hc]⟩
            conv => rhs; rw [htk, hr]
            rw [List.takeWhile_append_of_pos hall]
            simp [hcne]
          have := len_prefix len hm hpre
          have := hmax c hc
          omega
        · exact hbig

/-- **DR-039.c10** (fixed by #208): "Otherwise it is the runtime's own error, cut at a word to fit
the line, or inside a word longer than half the line." On every terminal the reason row keeps to
the line: cut at a word, or inside a word longer than half the line (`clip`), and never wider than
the terminal. -/
@[dr_claim "DR-039.c10"]
theorem reasonRow_fits (len : List Char → Nat) (hm : Mono len) (he : Ell len) (h0 : len [] = 0)
    (hs : ∀ p, len ("    ".toList ++ p) = 4 + len p)
    (consoleWidth : Nat) (why : List Char) :
    len (reasonRow len consoleWidth why) ≤ consoleWidth := by
  by_cases hw : max (min 8 consoleWidth) (min (consoleWidth - 1) 200) - 4 < 2
  · simp only [reasonRow, hw, ↓reduceIte, h0]; omega
  · simp only [reasonRow, hw, ↓reduceIte, hs]
    have := clip_fits len hm he h0 why (max (min 8 consoleWidth) (min (consoleWidth - 1) 200) - 4)
      (by omega)
    omega

/-- A space is not narrow-to-wide, so remembering it is remembering nothing. -/
theorem scan_space_none : ∀ (p : List Char) (b : Bool), scan p (some ' ') b = scan p none b
  | [], _ => rfl
  | _ :: rest, true => scan_space_none rest false
  | c :: rest, false => by
    simp only [scan]
    split
    · exact scan_space_none rest true
    · split
      · simp [vs16, narrowToWide]
      · split
        · exact scan_space_none rest false
        · rfl

/-- Four spaces in front take four cells. -/
theorem richCells_indent (p : List Char) : richCells ("    ".toList ++ p) = 4 + richCells p := by
  have : "    ".toList ++ p = ' ' :: ' ' :: ' ' :: ' ' :: p := rfl
  rw [this]
  simp only [richCells, scan, charCells]
  simp [scan_space_none]
  omega

/-- Before #208: on a terminal 7 cells wide the row of the error "unexpected token in the reply"
was 8 cells, `    une…`, and did not fit its line (rich wrapped it onto a second one). Untagged:
the record of the finding (DR-039.c10, nitheesh-me/autose#208). -/
theorem reason_row_overflows_narrow_terminal :
    let row := reasonRowBefore richCells 7 (pickWhy [] "unexpected token in the reply".toList)
    row = "    une…".toList ∧ richCells row > 7 := by
  decide +kernel

/-- Since #208 the same row is `    un…`, 7 cells. -/
example : reasonRow richCells 7 (pickWhy [] "unexpected token in the reply".toList) =
    "    un…".toList := by
  decide +kernel

end AutoSE.AgentLoop.Clip
