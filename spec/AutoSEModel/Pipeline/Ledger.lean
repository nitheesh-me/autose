/-
The requirements-ledger parser, line by line: `parse_requirements` and `require_same_ids` in
`src/logic/requirements.py` (DR-005, DR-017).

Text is a `List Char`. The model abstracts three things, and the differential test
(`tests/model/test_differential_pipeline.py`) generates ledgers inside that abstraction:

* whitespace is ASCII space and tab (`str.strip()` and `\s` agree on those);
* `casefold` is ASCII lower-casing, and `\w`/`[0-9A-Za-z]` are ASCII;
* a heading is judged one line at a time. `_HEADING` and `_NEXT_HEADING` are `re.MULTILINE`
  patterns whose `\s` can cross a newline (a line that is only `#` followed by a newline is a
  `_NEXT_HEADING`); the generator never writes such a line.

Everything else follows the code: the *last* `REQUIREMENTS STATUS` heading wins, the section
ends at the next heading, blank lines are skipped, the first non-item line ends the ledger once
an item has been read (and is an error before that), a repeated ID is an error, and a status
is looked up case-insensitively in the stage's own vocabulary.
-/
import AutoSEModel.Trace

namespace AutoSE.Pipeline.Ledger

abbrev Str := List Char

def isWs (c : Char) : Bool := c == ' ' || c == '\t'
/-- `_SEPARATOR = r"[—–-]"`. -/
def isSep (c : Char) : Bool := c == '—' || c == '–' || c == '-'
/-- `[0-9A-Za-z._-]`. -/
def isIdChar (c : Char) : Bool := c.isAlphanum || c == '.' || c == '_' || c == '-'
def lower (s : Str) : Str := s.map Char.toLower

/-- `str.strip()`. -/
def strip (s : Str) : Str := ((s.dropWhile isWs).reverse.dropWhile isWs).reverse

/-! ### `_ITEM.fullmatch` on a stripped line -/

/-- `\]\**\s*[—–-]\s+(?P<body>.+?)\s*$`, from just after `]`. -/
def afterStatus (r : Str) : Option Str :=
  match ((r.dropWhile (· == '*')).dropWhile isWs) with
  | s :: u =>
    if isSep s then
      match u with
      | w :: _ => if isWs w then
          let body := u.dropWhile isWs
          if body.isEmpty then none else some body
        else none
      | [] => none
    else none
  | [] => none

/-- `\[(?P<status>[^\]]+)\]` and the rest, from `[`. -/
def bracket (r : Str) : Option (Str × Str) :=
  match r with
  | '[' :: r8 =>
    let st := r8.takeWhile (· != ']')
    match r8.dropWhile (· != ']') with
    | ']' :: r10 =>
      if st.isEmpty then none else (afterStatus r10).map (st, ·)
    | _ => none
  | _ => none

/-- `R[0-9A-Za-z._-]*\**\s*\**` and the rest, from `R`. -/
def idPart (r : Str) : Option (Str × Str × Str) :=
  match r with
  | 'R' :: r3 =>
    let ident := 'R' :: r3.takeWhile isIdChar
    let r7 := ((r3.dropWhile isIdChar |>.dropWhile (· == '*')).dropWhile isWs).dropWhile (· == '*')
    (bracket r7).map fun (st, body) => (ident, st, body)
  | _ => none

/-- `_ITEM.fullmatch(line)`: `(id, raw status, body)`. -/
def matchItem (line : Str) : Option (Str × Str × Str) :=
  match line with
  | b :: rest =>
    if b == '-' || b == '*' then
      match rest with
      | w :: _ => if isWs w then idPart ((rest.dropWhile isWs).dropWhile (· == '*')) else none
      | [] => none
    else none
  | [] => none

/-! ### `_EVIDENCE.search(body)` -/

def evidenceWord : Str := "evidence:".toList

/-- `\s+[—–-]\s+Evidence:\s*(?P<evidence>.+)$` anchored at the start of `s`. -/
def evidenceAt (s : Str) : Option Str :=
  match s with
  | w :: _ =>
    if !isWs w then none else
    match s.dropWhile isWs with
    | c :: u =>
      if isSep c then
        match u with
        | w2 :: _ =>
          if !isWs w2 then none else
          let v := u.dropWhile isWs
          if lower (v.take 9) == evidenceWord then
            let e := (v.drop 9).dropWhile isWs
            if e.isEmpty then none else some e
          else none
        | [] => none
      else none
    | [] => none
  | [] => none

/-- The leftmost evidence match: `(text before it, evidence)`. -/
def evidenceSplit : Str → Option (Str × Str)
  | [] => none
  | c :: cs =>
    match evidenceAt (c :: cs) with
    | some e => some ([], e)
    | none => (evidenceSplit cs).map fun (pre, e) => (c :: pre, e)

/-! ### The section loop -/

structure LReq where
  id : Str
  description : Str
  status : Str
  evidence : Str
  deriving DecidableEq, Repr

inductive Err where
  | missingHeading
  | malformed (line : Str)
  | duplicate (id : Str)
  | badStatus (id : Str)
  | empty
  deriving DecidableEq, Repr

/-- `canonical.get(status.strip().casefold())`. -/
def canon (allowed : List Str) (raw : Str) : Option Str :=
  allowed.find? (fun a => lower a == lower (strip raw))

/-- One item, once matched: the body split into description and evidence. -/
def mkReq (ident status body : Str) : LReq :=
  let body := strip body
  match evidenceSplit body with
  | some (pre, e) => ⟨ident, strip pre, status, strip e⟩
  | none => ⟨ident, body, status, []⟩

/-- The `for raw_line in section.splitlines()` loop. `acc` is newest-first. -/
def parseLoop (allowed : List Str) : List Str → List LReq → Except Err (List LReq)
  | [], acc => if acc.isEmpty then .error .empty else .ok acc.reverse
  | l :: ls, acc =>
    let s := strip l
    if s.isEmpty then parseLoop allowed ls acc else
    match matchItem s with
    | none => if acc.isEmpty then .error (.malformed s) else .ok acc.reverse
    | some (ident, st, body) =>
      if acc.any (·.id == ident) then .error (.duplicate ident) else
      match canon allowed st with
      | none => .error (.badStatus ident)
      | some c => parseLoop allowed ls (mkReq ident c body :: acc)

/-! ### Headings, judged per line -/

def countHashes : Str → Nat × Str
  | '#' :: r => let (n, t) := countHashes r; (n + 1, t)
  | r => (0, r)

/-- `^#{1,6}\s*\**\s*REQUIREMENTS STATUS\s*\**\s*:?\s*$` (IGNORECASE) on one line. -/
def isLedgerHeading (line : Str) : Bool :=
  let (n, r) := countHashes line
  if n < 1 || n > 6 then false else
  let r := ((r.dropWhile isWs).dropWhile (· == '*')).dropWhile isWs
  let key := "requirements status".toList
  if lower (r.take key.length) != key then false else
  let r := (((r.drop key.length).dropWhile isWs).dropWhile (· == '*')).dropWhile isWs
  let r := match r with | ':' :: t => t | t => t
  (r.dropWhile isWs).isEmpty

/-- `^#{1,6}\s+` on one line (followed by more text on that line). -/
def isNextHeading (line : Str) : Bool :=
  let (n, r) := countHashes line
  if n < 1 || n > 6 then false else
  match r with
  | w :: _ => isWs w
  | [] => false

/-- The lines of the section: after the last ledger heading, up to the next heading. -/
def section? (lines : List Str) : Option (List Str) :=
  match (lines.zipIdx.filter (fun (l, _) => isLedgerHeading l)).getLast? with
  | none => none
  | some (_, i) => some ((lines.drop (i + 1)).takeWhile (fun l => !isNextHeading l))

/-- `str.splitlines()` on `\n` only. -/
def splitLines (s : Str) : List Str :=
  let parts := s.splitOn '\n'
  -- `"a\n".splitlines() == ["a"]`: a trailing newline does not start a line.
  if s.getLast? == some '\n' then parts.dropLast else parts

@[py_mirror "logic.requirements.parse_requirements"]
def parse (allowed : List Str) (text : Str) : Except Err (List LReq) :=
  match section? (splitLines text) with
  | none => .error .missingHeading
  | some sec => parseLoop allowed sec []

/-- The IDs a parse produced, or `none` on a format error. -/
def parsedIds (allowed : List Str) (text : Str) : Option (List Str) :=
  match parse allowed text with
  | .ok rs => some (rs.map (·.id))
  | .error _ => none

/-! ### `require_same_ids` -/

/-- `None` when the ID sets agree, else `(missing, added)` (Python sorts both for the
message; the model keeps first-appearance order). -/
@[py_mirror "logic.requirements.require_same_ids"]
def requireSameIds (expected actual : List Str) : Option (List Str × List Str) :=
  let missing := expected.filter (· ∉ actual)
  let added := actual.filter (· ∉ expected)
  if missing.isEmpty && added.isEmpty then none else some (missing, added)

def planStatuses : List Str := ["Not Started".toList]
def executeStatuses : List Str := ["Implemented".toList, "In Progress".toList, "Blocked".toList]
def validateStatuses : List Str := ["Verified".toList, "Failed".toList, "Unverified".toList]

/-! ## Lemmas about scanning an appended list -/

theorem dropWhile_append_stop {p : Char → Bool} (l : Str) (c : Char) (r : Str)
    (hl : ∀ x ∈ l, p x = true) (hc : p c = false) : (l ++ c :: r).dropWhile p = c :: r := by
  induction l with
  | nil => simp [hc]
  | cons x xs ih =>
    simp only [List.cons_append, List.dropWhile, hl x (by simp)]
    exact ih (fun y hy => hl y (by simp [hy]))

theorem takeWhile_append_stop {p : Char → Bool} (l : Str) (c : Char) (r : Str)
    (hl : ∀ x ∈ l, p x = true) (hc : p c = false) : (l ++ c :: r).takeWhile p = l := by
  induction l with
  | nil => simp [hc]
  | cons x xs ih =>
    simp only [List.cons_append, List.takeWhile, hl x (by simp)]
    rw [ih (fun y hy => hl y (by simp [hy]))]

/-! ## Proved claims -/

theorem sep_cases {sep : Char} (hs : isSep sep = true) : sep = '—' ∨ sep = '–' ∨ sep = '-' := by
  simp only [isSep, Bool.or_eq_true, beq_iff_eq] at hs
  rcases hs with (h | h) | h <;> simp [h]

theorem afterStatus_ok (sep c : Char) (t : Str) (hs : isSep sep = true) (hc : isWs c = false) :
    afterStatus (' ' :: sep :: ' ' :: c :: t) = some (c :: t) := by
  simp only [isWs] at hc
  rcases sep_cases hs with rfl | rfl | rfl <;>
    simp [afterStatus, List.dropWhile, isWs, isSep, show (c == ' ' || c == '\t') = false from hc]

theorem bracket_ok (status rest : Str) (hst : status ≠ []) (hst2 : ∀ x ∈ status, (x != ']') = true) :
    bracket ('[' :: (status ++ ']' :: rest)) = (afterStatus rest).map (status, ·) := by
  simp only [bracket]
  rw [takeWhile_append_stop _ _ _ hst2 (by decide), dropWhile_append_stop _ _ _ hst2 (by decide)]
  have hne : status.isEmpty = false := by cases status <;> simp_all
  simp [hne]

theorem idPart_ok (idt rest : Str) (hid : ∀ x ∈ idt, isIdChar x = true) :
    idPart ('R' :: (idt ++ ' ' :: '[' :: rest)) =
      (bracket ('[' :: rest)).map fun (st, body) => ('R' :: idt, st, body) := by
  simp only [idPart]
  rw [takeWhile_append_stop _ _ _ hid (by decide), dropWhile_append_stop _ _ _ hid (by decide)]
  simp [List.dropWhile, isWs]

/-- The canonical item line, as `format_requirements` renders it with a chosen bullet and
separator. -/
def itemLine (bullet : Char) (ident status : Str) (sep : Char) (body : Str) : Str :=
  bullet :: ' ' :: (ident ++ ' ' :: '[' :: (status ++ ']' :: ' ' :: sep :: ' ' :: body))

/-- A well-formed item matches with its own parts, for any of the three separators and either
bullet. -/
theorem item_matches (bullet sep : Char) (idt status body : Str)
    (hb : bullet = '-' ∨ bullet = '*') (hs : isSep sep = true)
    (hid : ∀ x ∈ idt, isIdChar x = true)
    (hst : status ≠ []) (hst2 : ∀ x ∈ status, (x != ']') = true)
    (hbody : ∃ c t, body = c :: t ∧ isWs c = false) :
    matchItem (itemLine bullet ('R' :: idt) status sep body) =
      some ('R' :: idt, status, body) := by
  obtain ⟨c, t, rfl, hc⟩ := hbody
  have h1 : matchItem (itemLine bullet ('R' :: idt) status sep (c :: t)) =
      idPart ('R' :: (idt ++ ' ' :: '[' :: (status ++ ']' :: ' ' :: sep :: ' ' :: c :: t))) := by
    rcases hb with rfl | rfl <;> simp [matchItem, itemLine, isWs, List.dropWhile]
  rw [h1, idPart_ok _ _ hid, bracket_ok _ _ hst hst2, afterStatus_ok _ _ _ hs hc]
  rfl

/-- DR-017: an em dash, en dash or hyphen separator gives the same requirement. -/
@[dr_claim "DR-017.c1"]
theorem separator_is_presentation (bullet s₁ s₂ : Char) (idt status body : Str)
    (hb : bullet = '-' ∨ bullet = '*') (h₁ : isSep s₁ = true) (h₂ : isSep s₂ = true)
    (hid : ∀ x ∈ idt, isIdChar x = true)
    (hst : status ≠ []) (hst2 : ∀ x ∈ status, (x != ']') = true)
    (hbody : ∃ c t, body = c :: t ∧ isWs c = false) :
    matchItem (itemLine bullet ('R' :: idt) status s₁ body) =
      matchItem (itemLine bullet ('R' :: idt) status s₂ body) := by
  rw [item_matches bullet s₁ idt status body hb h₁ hid hst hst2 hbody,
      item_matches bullet s₂ idt status body hb h₂ hid hst hst2 hbody]

theorem find?_some_mem {p : Str → Bool} {l : List Str} {a : Str} (h : l.find? p = some a) :
    a ∈ l ∧ p a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

/-- DR-017: any capitalisation of a status reads as its canonical spelling, and only as a
status of this stage. -/
@[dr_claim "DR-017.c2"]
theorem status_case_normalised (allowed : List Str) (raw raw' : Str)
    (h : lower (strip raw) = lower (strip raw')) : canon allowed raw = canon allowed raw' := by
  simp [canon, h]

theorem canon_sound (allowed : List Str) (raw c : Str) (h : canon allowed raw = some c) :
    c ∈ allowed ∧ lower c = lower (strip raw) := by
  have := find?_some_mem h
  exact ⟨this.1, by simpa using this.2⟩

/-- DR-017: prose after at least one item ends the ledger; it is not an error. -/
@[dr_claim "DR-017.c3"]
theorem prose_ends_ledger (allowed : List Str) (l : Str) (ls : List Str) (acc : List LReq)
    (hl : (strip l).isEmpty = false) (hm : matchItem (strip l) = none) (hacc : acc ≠ []) :
    parseLoop allowed (l :: ls) acc = .ok acc.reverse := by
  have : acc.isEmpty = false := by cases acc <;> simp_all
  simp [parseLoop, hl, hm, this]

theorem nodup_rev {l : List Str} (h : l.Nodup) : l.reverse.Nodup := by
  unfold List.Nodup at *; rw [List.pairwise_reverse]; exact h.imp (fun h' e => h' e.symm)

theorem mkReq_id (i st b : Str) : (mkReq i st b).id = i := by
  simp only [mkReq]; split <;> rfl

theorem mkReq_status (i st b : Str) : (mkReq i st b).status = st := by
  simp only [mkReq]; split <;> rfl

theorem fin_ok (allowed : List Str) (acc rs' : List LReq)
    (hacc : (acc.map (·.id)).Nodup) (hst : ∀ r ∈ acc, r.status ∈ allowed)
    (e : Except.ok (ε := Err) acc.reverse = .ok rs') :
    (rs'.map (·.id)).Nodup ∧ ∀ r ∈ rs', r.status ∈ allowed := by
  cases e
  exact ⟨by rw [List.map_reverse]; exact nodup_rev hacc, fun r hr => hst r (List.mem_reverse.mp hr)⟩

/-- Every ledger that parses has distinct IDs, and statuses from the stage's own vocabulary. -/
theorem parseLoop_sound (allowed : List Str) (ls : List Str) (acc rs : List LReq)
    (hacc : (acc.map (·.id)).Nodup) (hst : ∀ r ∈ acc, r.status ∈ allowed)
    (h : parseLoop allowed ls acc = .ok rs) :
    (rs.map (·.id)).Nodup ∧ ∀ r ∈ rs, r.status ∈ allowed := by
  induction ls generalizing acc with
  | nil =>
    simp only [parseLoop] at h
    cases hE : acc.isEmpty <;> simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
    · exact fin_ok allowed acc _ hacc hst h
    · cases h
  | cons l ls ih =>
    simp only [parseLoop] at h
    cases hb : (strip l).isEmpty <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h
    · cases hm : matchItem (strip l) with
      | none =>
        simp only [hm] at h
        cases hE : acc.isEmpty <;> simp only [hE, Bool.false_eq_true, ↓reduceIte] at h
        · exact fin_ok allowed acc _ hacc hst h
        · cases h
      | some x =>
        obtain ⟨ident, st, body⟩ := x
        simp only [hm] at h
        cases hd : acc.any (·.id == ident) <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at h
        · cases hc : canon allowed st <;> simp only [hc] at h
          · cases h
          · rename_i c
            apply ih _ _ _ h
            · simp only [List.map_cons, List.nodup_cons, mkReq_id]
              refine ⟨?_, hacc⟩
              simp only [List.any_eq_false, beq_iff_eq] at hd
              simp only [List.mem_map, not_exists, not_and]
              intro r hr hid; exact hd r hr hid
            · intro r hr
              simp only [List.mem_cons] at hr
              rcases hr with rfl | hr
              · rw [mkReq_status]; exact (canon_sound _ _ _ hc).1
              · exact hst r hr
        · cases h
    · exact ih acc hacc hst h

/-- DR-017: a duplicate requirement ID is never accepted. -/
@[dr_claim "DR-017.c4"]
theorem parsed_ids_distinct (allowed : List Str) (text : Str) (rs : List LReq)
    (h : parse allowed text = .ok rs) : (rs.map (·.id)).Nodup := by
  simp only [parse] at h
  split at h
  · cases h
  · exact (parseLoop_sound allowed _ [] rs (by simp) (by simp) h).1

/-- DR-017: a parsed status always belongs to the parsing stage's vocabulary, and is the
canonical spelling of the written one; `Implemented` cannot become `Verified`. -/
@[dr_claim "DR-017.c5"]
theorem status_in_vocabulary (allowed : List Str) (text : Str) (rs : List LReq)
    (h : parse allowed text = .ok rs) : ∀ r ∈ rs, r.status ∈ allowed := by
  simp only [parse] at h
  split at h
  · cases h
  · exact (parseLoop_sound allowed _ [] rs (by simp) (by simp) h).2

theorem implemented_not_verified :
    canon validateStatuses "implemented".toList = none ∧
    canon validateStatuses "IMPLEMENTED".toList = none := by decide +kernel

/-- DR-017: a malformed line before any item is a format error, not an empty ledger. -/
@[dr_claim "DR-017.c6"]
theorem malformed_first_line_rejected (allowed : List Str) (l : Str) (ls : List Str)
    (hl : (strip l).isEmpty = false) (hm : matchItem (strip l) = none) :
    parseLoop allowed (l :: ls) [] = .error (.malformed (strip l)) := by
  simp [parseLoop, hl, hm]

/-- DR-005: the ID check passes exactly when the two ID sets are equal: nothing invented,
dropped, split or renamed. -/
@[dr_claim "DR-005.c1"]
theorem same_ids_iff (expected actual : List Str) :
    requireSameIds expected actual = none ↔ (∀ e ∈ expected, e ∈ actual) ∧ ∀ a ∈ actual, a ∈ expected := by
  simp only [requireSameIds]
  have key : ((expected.filter (· ∉ actual)).isEmpty && (actual.filter (· ∉ expected)).isEmpty) = true ↔
      (∀ e ∈ expected, e ∈ actual) ∧ ∀ a ∈ actual, a ∈ expected := by
    simp [List.isEmpty_iff, List.filter_eq_nil_iff]
  constructor
  · intro h
    cases hk : ((expected.filter (· ∉ actual)).isEmpty && (actual.filter (· ∉ expected)).isEmpty)
    · simp [hk] at h; exact h
    · exact key.mp hk
  · intro h; simpa using h

/-- DR-017: a requirement lost downstream surfaces as "dropped": it is in the missing list. -/
@[dr_claim "DR-017.c7"]
theorem lost_requirement_is_dropped (expected actual : List Str) (r : Str)
    (he : r ∈ expected) (ha : r ∉ actual) :
    ∃ missing added, requireSameIds expected actual = some (missing, added) ∧ r ∈ missing := by
  have hm : r ∈ expected.filter (· ∉ actual) := by simp [he, ha]
  have hne : (expected.filter (· ∉ actual)).isEmpty = false := by
    cases h : expected.filter (· ∉ actual) with
    | nil => rw [h] at hm; cases hm
    | cons _ _ => rfl
  exact ⟨_, _, by simp only [requireSameIds, hne, Bool.false_and]; rfl, hm⟩

/-- The story DR-017 tells, end to end: Execute's R2 line is malformed after a valid R1, so the
ledger ends at R1 (no format error), and the ID check names R2 as dropped. -/
theorem malformed_r2_surfaces_as_dropped :
    let text := ("Done.\n## REQUIREMENTS STATUS\n- R1 [Implemented] — a\n- R2 Implemented — b\n").toList
    parsedIds executeStatuses text = some [['R', '1']] ∧
    requireSameIds [['R', '1'], ['R', '2']] [['R', '1']] = some ([['R', '2']], []) := by
  decide +kernel

/-! ## A later stage keeps the plan's requirement text (#6) -/

/-- The ASCII characters `str.split()` splits on: the six whitespace characters and the four
separators `\x1c`–`\x1f`. (`str.split()` also splits on non-ASCII separators such as U+00A0;
the model leaves them out.) -/
def isSpace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' ||
  c == '\x1c' || c == '\x1d' || c == '\x1e' || c == '\x1f'

def wordsAux : Str → Str → List Str
  | [], cur => if cur.isEmpty then [] else [cur.reverse]
  | c :: cs, cur =>
    if isSpace c then (if cur.isEmpty then wordsAux cs [] else cur.reverse :: wordsAux cs [])
    else wordsAux cs (c :: cur)

/-- `str.split()`: the words of a text, whatever whitespace is between them. -/
def words (s : Str) : List Str := wordsAux s []

/-- The planned requirement with this ID. (Python's `dict` keeps the last of a repeated ID and
`find?` the first; a parsed ledger never repeats one, `parsed_ids_distinct`.) -/
def plannedFor (planned : List LReq) (i : Str) : Option LReq := planned.find? (·.id == i)

/-- What a later stage's requirement becomes: the plan's text, with its own status and
evidence. -/
def keepOne (planned : List LReq) (a : LReq) : LReq :=
  match plannedFor planned a.id with
  | some p => { a with description := p.description }
  | none => a

/-- Whether the stage gave this requirement other text than the plan, beyond whitespace. -/
def textDiffers (planned : List LReq) (a : LReq) : Bool :=
  match plannedFor planned a.id with
  | some p => words p.description != words a.description
  | none => false

/-- `keep_planned_text`: the ledger, and the IDs whose text differed. -/
@[py_mirror "logic.requirements.keep_planned_text"]
def keepPlannedText (planned actual : List LReq) : List LReq × List Str :=
  (actual.map (keepOne planned), (actual.filter (textDiffers planned)).map (·.id))

/-- `REQUIREMENT_TEXT_FIXED`. -/
def textFixed : Str := "requirement text is fixed by the plan".toList

/-- `_text_kept_feedback`: the stage's feedback when its ledger gave requirements other text. -/
@[py_mirror "logic.workflows.staged._text_kept_feedback"]
def textKeptFeedback (ids : List Str) : Str :=
  if ids.isEmpty then [] else textFixed ++ ": kept the planned text of ".toList ++ ", ".toList.intercalate ids

/-- The feedback says "requirement text is fixed by the plan" exactly when some text differed. -/
theorem feedback_notes_text (ids : List Str) : textFixed <+: textKeptFeedback ids ↔ ids ≠ [] := by
  cases ids with
  | nil => simp [textKeptFeedback, textFixed]
  | cons i rest =>
    simp only [textKeptFeedback, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, ne_eq,
      reduceCtorEq, not_false_eq_true, iff_true, List.append_assoc]
    exact List.prefix_append _ _

theorem keepOne_id (planned : List LReq) (a : LReq) : (keepOne planned a).id = a.id := by
  unfold keepOne; split <;> rfl

theorem keepOne_status (planned : List LReq) (a : LReq) :
    (keepOne planned a).status = a.status := by
  unfold keepOne; split <;> rfl

theorem keepOne_evidence (planned : List LReq) (a : LReq) :
    (keepOne planned a).evidence = a.evidence := by
  unfold keepOne; split <;> rfl

theorem plannedFor_some (planned : List LReq) (i : Str) (h : i ∈ planned.map (·.id)) :
    ∃ p, plannedFor planned i = some p := by
  simp only [List.mem_map] at h
  obtain ⟨q, hq, rfl⟩ := h
  cases hf : plannedFor planned q.id with
  | some p => exact ⟨p, rfl⟩
  | none =>
    simp only [plannedFor, List.find?_eq_none] at hf
    exact absurd (by simp) (hf q hq)

/-- DR-005 (#6): a later stage updates only the status and evidence. Whenever its ledger
passes the ID check (DR-005.c1), what is kept has the stage's IDs, statuses and evidence, in its
order, and every requirement's text is the plan's. A text that differs, beyond whitespace, is
noted by ID, and the stage's feedback then says "requirement text is fixed by the plan"; it is not
a refusal: the result is defined for every ledger the ID check accepts. -/
@[dr_claim "DR-005.c5" "DR-005.c6"]
theorem downstream_updates_status_only (planned actual : List LReq)
    (h : requireSameIds (planned.map (·.id)) (actual.map (·.id)) = none) :
    (keepPlannedText planned actual).1.map (·.id) = actual.map (·.id) ∧
    (keepPlannedText planned actual).1.map (·.status) = actual.map (·.status) ∧
    (keepPlannedText planned actual).1.map (·.evidence) = actual.map (·.evidence) ∧
    (∀ r ∈ (keepPlannedText planned actual).1,
      (plannedFor planned r.id).map (·.description) = some r.description) ∧
    (∀ a ∈ actual, (∃ p, plannedFor planned a.id = some p ∧
        words p.description ≠ words a.description) → a.id ∈ (keepPlannedText planned actual).2) ∧
    (∀ i ∈ (keepPlannedText planned actual).2, ∃ a ∈ actual, a.id = i ∧
      ∃ p, plannedFor planned a.id = some p ∧ words p.description ≠ words a.description) ∧
    (textFixed <+: textKeptFeedback (keepPlannedText planned actual).2 ↔
      (keepPlannedText planned actual).2 ≠ []) := by
  have hall := ((same_ids_iff _ _).mp h).2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, feedback_notes_text _⟩
  · simp [keepPlannedText, keepOne_id]
  · simp [keepPlannedText, keepOne_status]
  · simp [keepPlannedText, keepOne_evidence]
  · intro r hr
    simp only [keepPlannedText, List.mem_map] at hr
    obtain ⟨a, ha, rfl⟩ := hr
    obtain ⟨p, hp⟩ := plannedFor_some planned a.id (hall _ (List.mem_map_of_mem ha))
    simp [keepOne, hp]
  · intro a ha ⟨p, hp, hne⟩
    simp only [keepPlannedText, List.mem_map, List.mem_filter]
    exact ⟨a, ⟨ha, by simp [textDiffers, hp, hne]⟩, rfl⟩
  · intro i hi
    simp only [keepPlannedText, List.mem_map, List.mem_filter] at hi
    obtain ⟨a, ⟨ha, hd⟩, rfl⟩ := hi
    refine ⟨a, ha, rfl, ?_⟩
    unfold textDiffers at hd
    split at hd
    · rename_i p hp
      exact ⟨p, hp, by simpa using hd⟩
    · cases hd

/-- The #6 witness, now: Execute's R1 keeps the plan's text, takes `Implemented`, and is noted. -/
theorem description_rewrite_kept :
    keepPlannedText
      [⟨"R1".toList, "divide() raises ValueError on zero".toList, "Not Started".toList, []⟩]
      [⟨"R1".toList, "documented that divide() may fail".toList, "Implemented".toList, []⟩] =
    ([⟨"R1".toList, "divide() raises ValueError on zero".toList, "Implemented".toList, []⟩],
     ["R1".toList]) := by decide +kernel

/-- Whitespace alone is not other text. -/
theorem whitespace_is_not_a_rewrite :
    (keepPlannedText [⟨"R1".toList, "a  b".toList, [], []⟩] [⟨"R1".toList, " a\tb ".toList, [], []⟩]).2
      = [] := by decide +kernel

/-! ### Rendering, payload and summary -/

/-- `Requirement.is_verified`. -/
@[py_mirror "logic.requirements.Requirement.is_verified"]
def LReq.isVerified (r : LReq) : Bool := r.status == "Verified".toList

/-- `Requirement.render`: `- ID [Status] — description`, and ` — Evidence: …` when there is
evidence. -/
@[py_mirror "logic.requirements.Requirement.render"]
def LReq.render (r : LReq) : Str :=
  let line := "- ".toList ++ r.id ++ " [".toList ++ r.status ++ "] — ".toList ++ r.description
  if r.evidence.isEmpty then line else line ++ " — Evidence: ".toList ++ r.evidence

/-- `format_requirements`: the heading, then each requirement's line. -/
@[py_mirror "logic.requirements.format_requirements"]
def formatRequirements (rs : List LReq) : Str :=
  List.intercalate ['\n'] ("## REQUIREMENTS STATUS".toList :: rs.map LReq.render)

/-- `as_payload`: each requirement as `(id, status, description, evidence)`, the dictionary's
keys in that order. -/
@[py_mirror "logic.requirements.as_payload"]
def asPayload (rs : List LReq) : List (Str × Str × Str × Str) :=
  rs.map fun r => (r.id, r.status, r.description, r.evidence)

/-- How many requirements have each status, statuses in sorted order. -/
def statusCounts (rs : List LReq) : List (Str × Nat) :=
  let statuses := (rs.map (·.status)).eraseDups.mergeSort (fun a b => decide (String.ofList a ≤ String.ofList b))
  statuses.map fun s => (s, (rs.filter (·.status == s)).length)

/-- `summarise`: "no requirements", or the count and each status's count, lower-cased. -/
@[py_mirror "logic.requirements.summarise"]
def summarise (rs : List LReq) : Str :=
  if rs.isEmpty then "no requirements".toList
  else (toString rs.length).toList ++ " requirement(s): ".toList ++
    List.intercalate ", ".toList ((statusCounts rs).map fun (s, n) =>
      (toString n).toList ++ [' '] ++ lower s)

/-- Python's `str.strip()` on the whitespace the generator writes (space, tab, newline). -/
def pyStrip (s : Str) : Str :=
  let sp (c : Char) := c == ' ' || c == '\t' || c == '\n'
  ((s.dropWhile sp).reverse.dropWhile sp).reverse

def pyRstrip (s : Str) : Str :=
  let sp (c : Char) := c == ' ' || c == '\t' || c == '\n'
  (s.reverse.dropWhile sp).reverse

/-- Where each line starts in the text it was split from. -/
def lineStarts : List Str → Nat → List Nat
  | [], _ => []
  | l :: ls, at_ => at_ :: lineStarts ls (at_ + l.length + 1)

/-- `strip_requirements_section`: with no ledger heading, the text as it is; else the text
before the last one, joined to the text from the next heading after it, stripped, or only
the text before it, right-stripped. Headings are judged per line, as in `parse`. -/
@[py_mirror "logic.requirements.strip_requirements_section"]
def stripRequirementsSection (text : Str) : Str :=
  let lines := text.splitOn '\n'
  let starts := lineStarts lines 0
  let indexed := lines.zip starts |>.zipIdx
  match (indexed.filter fun ((l, _), _) => isLedgerHeading l).getLast? with
  | none => text
  | some ((_, start), i) =>
    match (indexed.drop (i + 1)).find? (fun ((l, _), _) => isNextHeading l) with
    | some ((_, next), _) => pyStrip (text.take start ++ text.drop next)
    | none => pyRstrip (text.take start)

end AutoSE.Pipeline.Ledger
