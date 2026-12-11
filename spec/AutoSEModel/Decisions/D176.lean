/-
Decision #176 (https://github.com/nitheesh-me/autose/discussions/176, from #89 and #165): should
pruning count the session files that listing skips?

Since #165, `FileSessionStore._read` skips a file whose name is not the one its record's id
gives (a copy such as `s1 (copy).json`). Before #176 `_prune` kept the newest `max(1, cap)` files
of the directory by mtime, skipped or not. So a newer copy took a session's slot, and the
session's own file could be removed before `cap` newer sessions existed; the copy then stayed,
unlisted, with a note naming the file to restore. Decided D: since #176 only names shaped like
an id are pruned (`now176`, `now_satisfies_D` at the end).

The options are stated over a prune function `P` (cap, files → files kept), with files as the
Store mirrors see them (`SFile`: name and the id inside) plus an mtime, and with `readFile`
(`_read`) deciding what lists. Writing them down showed that no prune that reads only names and
mtimes can keep every session until `cap` newer sessions exist and also remove it once they
do: the same names and mtimes can be one session and its copy, or two sessions.

None of these theorems is tagged; they record the decision, not a claim.
-/
import AutoSEModel.Session.Store

namespace AutoSE.Decisions.D176

open AutoSE.Session.Store

/-- A file in the sessions directory: what `_read` sees, and its mtime. -/
structure PFile where
  file : SFile
  mtime : Nat
  deriving DecidableEq, Repr

/-- A prune: the cap and the directory's files, to the files kept. -/
abbrev PruneFn := Nat → List PFile → List PFile

/-- The file lists (`_read` reads a session from it). -/
def lists (f : PFile) : Bool := (readFile f.file).isSome

/-- How many listed files in `fs` are newer than `f`. -/
def newer (fs : List PFile) (f : PFile) : Nat :=
  (fs.filter (fun g => lists g && decide (f.mtime < g.mtime))).length

/-- What a prune may read without opening a file: names and mtimes. -/
def key (f : PFile) : String × Nat := (f.file.name, f.mtime)

/-- `_prune` before #176 (`pruneBefore`): the newest `max 1 cap` files by mtime, listed or not. -/
def before176 : PruneFn := fun cap fs => pruneBefore (·.mtime) cap fs

/-- `_prune` since #176 (`pruneSessions`): option D. -/
def now176 : PruneFn := fun cap fs => pruneSessions (·.file.name) (·.mtime) cap fs

/-- A prune only removes files. -/
def onlyRemoves (P : PruneFn) : Prop := ∀ cap fs, ∀ x ∈ P cap fs, x ∈ fs

/-- No session goes early: a listed file with fewer than `max 1 cap` newer sessions is kept. -/
def keepsYoung (P : PruneFn) : Prop :=
  ∀ cap fs, ∀ f ∈ fs, lists f = true → newer fs f < max 1 cap → f ∈ P cap fs

/-- DR-026.c14 for sessions: a listed file with `max 1 cap` or more newer sessions goes. -/
def dropsOld (P : PruneFn) : Prop :=
  ∀ cap fs, ∀ f ∈ fs, lists f = true → max 1 cap ≤ newer fs f → f ∉ P cap fs

/-- The prune opens no file: stores with the same names and mtimes keep the same names. -/
def cheap (P : PruneFn) : Prop :=
  ∀ cap fs fs', fs.map key = fs'.map key → (P cap fs).map key = (P cap fs').map key

/-- A name `_path` can write: `_safe_id` leaves it as it is (not `s1 (copy)`). -/
def safeNamed (n : String) : Bool := safeId n == n

-- `idShaped` (a name shaped like an id `new_session_id` makes) is the Store mirror of
-- `_is_session_name`, which #176 added.

/-- Option A, leave it as is: prune as before #176. -/
def optionA (P : PruneFn) : Prop := ∀ cap fs, P cap fs = before176 cap fs

/-- Option B, `_prune` reads every file: it counts and removes only sessions that list, and
leaves every skipped file where it is. -/
def optionB (P : PruneFn) : Prop :=
  onlyRemoves P ∧ keepsYoung P ∧ dropsOld P ∧
  ∀ cap fs, ∀ f ∈ fs, lists f = false → f ∈ P cap fs

/-- A cheap prune that counts only the names `counted` accepts and leaves every other file. -/
def byNames (counted : String → Bool) (P : PruneFn) : Prop :=
  onlyRemoves P ∧ cheap P ∧ ∀ cap fs, ∀ f ∈ fs, counted f.file.name = false → f ∈ P cap fs

/-- Option C, prune only names `_safe_id` could produce. -/
def optionC (P : PruneFn) : Prop := byNames safeNamed P

/-- Option D, prune only names shaped like the ids AutoSE makes. -/
def optionD (P : PruneFn) : Prop := byNames idShaped P

/-! ### Stores -/

def session (n : String) (t : Nat) : PFile := ⟨⟨n, n⟩, t⟩

/-- A session id. -/
def s1 : String := "20261208-101500-a1b2c3"

/-- #89 at the cap: `s1`, then its copy, newer. -/
def withCopy : List PFile := [session s1 1, ⟨⟨s1 ++ " (copy)", s1⟩, 2⟩]

/-- The same, with the copy named as a save could name a file (`backup.json`). -/
def withBackup : List PFile := [session s1 1, ⟨⟨"backup", s1⟩, 2⟩]

/-- The same, with the copy given another id's shape. -/
def withIdShapedCopy : List PFile := [session s1 1, ⟨⟨"20261208-101500-a1b2c4", s1⟩, 2⟩]

/-- Two sessions with the names and mtimes of `withBackup`. -/
def twoSessions : List PFile := [session s1 1, session "backup" 2]

/-! ### What the code satisfied before #176 (with #165 merged) -/

theorem eq_of_length_le_one {α : Type} : ∀ {l : List α}, l.length ≤ 1 → ∀ {x y : α}, x ∈ l →
    y ∈ l → x = y
  | [], _, _, _, hx, _ => by simp at hx
  | [_], _, _, _, hx, hy => by simp at hx hy; rw [hx, hy]
  | _ :: _ :: _, h, _, _, _, _ => by simp at h

/-- At a cap of 1, before176's prune removes a file when a different one is newer. -/
theorem before_drops_older (fs : List PFile) (a b : PFile) (hb : b ∈ fs) (hne : a ≠ b)
    (hlt : a.mtime < b.mtime) : a ∉ before176 1 fs := by
  intro ha
  have ⟨hlen, hord, hpart⟩ := prune_keeps_most_recent (·.mtime) 1 fs
  rcases List.mem_append.mp ((hpart b).mp hb) with hk | hp
  · exact hne (eq_of_length_le_one hlen ha hk)
  · have := hord a ha b hp; simp at this; omega

/-- The prune before #176 is option A and only removes files, but takes a session early: at a cap of 1
it keeps the newer copy and removes `s1.json`, though no newer session exists. -/
theorem before_satisfies :
    optionA before176 ∧ onlyRemoves before176 ∧ ¬ keepsYoung before176 := by
  refine ⟨fun _ _ => rfl, fun cap fs x hx => ?_, fun h => ?_⟩
  · have := (prune_keeps_most_recent (·.mtime) cap fs).2.2 x
    exact this.mpr (List.mem_append_left _ hx)
  · exact before_drops_older withCopy (session s1 1) ⟨⟨s1 ++ " (copy)", s1⟩, 2⟩
      (by simp [withCopy]) (by decide) (by decide)
      (h 1 withCopy (session s1 1) (by simp [withCopy]) (by decide +kernel)
        (by decide +kernel))

/-! ### The conflict -/

/-- No prune that opens no file keeps every session until `max 1 cap` newer ones exist and
removes it once they do. `withBackup` and `twoSessions` have the same names and mtimes; at a cap
of 1 the first must keep `s1` (its copy is not a session) and the second must remove it. -/
theorem cheap_conflicts_with_young_and_old (P : PruneFn) (hc : cheap P) (hr : onlyRemoves P)
    (hy : keepsYoung P) (ho : dropsOld P) : False := by
  have hkeep : session s1 1 ∈ P 1 withBackup :=
    hy 1 withBackup _ (by simp [withBackup]) (by decide +kernel) (by decide +kernel)
  have hgone : session s1 1 ∉ P 1 twoSessions :=
    ho 1 twoSessions _ (by simp [twoSessions]) (by decide +kernel) (by decide +kernel)
  have heq := hc 1 withBackup twoSessions (by decide +kernel)
  have hk : (s1, 1) ∈ (P 1 withBackup).map key := List.mem_map.mpr ⟨_, hkeep, rfl⟩
  rw [heq] at hk
  obtain ⟨y, hy', hky⟩ := List.mem_map.mp hk
  have hyin := hr 1 twoSessions y hy'
  have : y = session s1 1 := by
    simp only [twoSessions, List.mem_cons, List.not_mem_nil, or_false] at hyin
    rcases hyin with rfl | rfl
    · rfl
    · simp [key, session, s1] at hky
  exact hgone (this ▸ hy')

/-- So B is not cheap: it must open the files. -/
theorem B_not_cheap (P : PruneFn) (hb : optionB P) : ¬ cheap P :=
  fun hc => cheap_conflicts_with_young_and_old P hc hb.1 hb.2.1 hb.2.2.1

/-! ### B and C are satisfiable -/

/-- A prune for B: keep a file unless it lists and has `max 1 cap` newer sessions. -/
def pruneB : PruneFn := fun cap fs =>
  fs.filter (fun f => !lists f || decide (newer fs f < max 1 cap))

theorem pruneB_meets_B : optionB pruneB := by
  refine ⟨fun cap fs x hx => (List.mem_filter.mp hx).1, fun cap fs f hf hl hn => ?_,
    fun cap fs f hf hl hn => ?_, fun cap fs f hf hl => ?_⟩
  · exact List.mem_filter.mpr ⟨hf, by simp [hl, hn]⟩
  · intro h; have := (List.mem_filter.mp h).2; simp [hl] at this; omega
  · exact List.mem_filter.mpr ⟨hf, by simp [hl]⟩

/-- A prune by names: keep the names `counted` rejects, and among the rest the files with
fewer than `max 1 cap` newer ones, by name and mtime alone. -/
def keepBy (counted : String → Bool) (ks : List (String × Nat)) (cap : Nat) (k : String × Nat) :
    Bool :=
  !counted k.1 ||
    decide ((ks.filter (fun j => counted j.1 && decide (k.2 < j.2))).length < max 1 cap)

def pruneBy (counted : String → Bool) : PruneFn := fun cap fs =>
  fs.filter (fun f => keepBy counted (fs.map key) cap (key f))

theorem pruneBy_keys (counted : String → Bool) (cap : Nat) (fs : List PFile) :
    (pruneBy counted cap fs).map key = (fs.map key).filter (keepBy counted (fs.map key) cap) := by
  simp only [pruneBy, List.filter_map]; rfl

theorem pruneBy_meets (counted : String → Bool) : byNames counted (pruneBy counted) := by
  refine ⟨fun cap fs x hx => (List.mem_filter.mp hx).1, fun cap fs fs' h => ?_,
    fun cap fs f hf ho => List.mem_filter.mpr ⟨hf, ?_⟩⟩
  · rw [pruneBy_keys, pruneBy_keys, h]
  · simp [keepBy, key, ho]

theorem pruneC_meets_C : optionC (pruneBy safeNamed) := pruneBy_meets _
theorem pruneD_meets_D : optionD (pruneBy idShaped) := pruneBy_meets _

/-- What C does with the copies: it keeps `s1` beside `… (copy)`, but with `backup` it removes
`s1` early, as before176. -/
theorem C_on_the_copies :
    session s1 1 ∈ pruneBy safeNamed 1 withCopy ∧ session s1 1 ∉ pruneBy safeNamed 1 withBackup := by
  decide +kernel

/-- What D does: it keeps `s1` beside both, and removes it early only when the copy is named
like another id. -/
theorem D_on_the_copies :
    session s1 1 ∈ pruneBy idShaped 1 withCopy ∧ session s1 1 ∈ pruneBy idShaped 1 withBackup ∧
    session s1 1 ∉ pruneBy idShaped 1 withIdShapedCopy := by
  decide +kernel

/-- Before #176, `s1` was removed in both. -/
theorem before_on_the_copies :
    session s1 1 ∉ before176 1 withCopy ∧ session s1 1 ∉ before176 1 withBackup :=
  ⟨before_drops_older withCopy _ ⟨⟨s1 ++ " (copy)", s1⟩, 2⟩ (by simp [withCopy]) (by decide)
    (by decide),
   before_drops_older withBackup _ ⟨⟨"backup", s1⟩, 2⟩ (by simp [withBackup]) (by decide)
    (by decide)⟩

/-! ### Decided: D (#176), and what the code satisfies now -/

/-- The code since #176 meets option D: it only removes files, opens none, and leaves every
name not shaped like an id. -/
theorem now_satisfies_D : optionD now176 := by
  refine ⟨fun cap fs x hx => ?_, fun cap fs fs' h => ?_, fun cap fs f hf ho => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · have := ((prune_keeps_most_recent (·.mtime) cap _).2.2 x).mpr (List.mem_append_left _ h)
      exact (List.mem_filter.mp this).1
    · exact (List.mem_filter.mp h).1
  · have hk : ∀ gs : List PFile, (now176 cap gs).map key =
        (((gs.map key).filter (idShaped ∘ Prod.fst)).mergeSort
            (fun a b => decide (a.2 ≥ b.2))).take (max 1 cap) ++
          (gs.map key).filter (fun k => !idShaped k.1) := by
      intro gs
      simp only [now176, pruneSessions, prune, List.map_append, List.map_take]
      rw [List.map_mergeSort (f := key) (r := fun a b : PFile => decide (a.mtime ≥ b.mtime))
        (s := fun a b : String × Nat => decide (a.2 ≥ b.2)) (fun a _ b _ => rfl)]
      rw [List.filter_map, List.filter_map]; rfl
    rw [hk, hk, h]
  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hf, by simpa using ho⟩)

/-- On the copies: the code now keeps `s1` beside `… (copy)` and `backup`, and removes it early
only beside a copy named like another id, as D does. -/
theorem now_on_the_copies :
    session s1 1 ∈ now176 1 withCopy ∧ session s1 1 ∈ now176 1 withBackup ∧
    session s1 1 ∉ now176 1 withIdShapedCopy := by
  refine ⟨?_, ?_, fun h => ?_⟩
  rotate_left 2
  · rcases List.mem_append.mp h with h' | h'
    · exact before_drops_older (withIdShapedCopy.filter (idShaped ∘ (·.file.name)))
        (session s1 1) ⟨⟨"20261208-101500-a1b2c4", s1⟩, 2⟩ (by decide +kernel) (by decide)
        (by decide) h'
    · revert h'; decide +kernel
  · exact List.mem_append_left _ (by
      have h := (prune_keeps_most_recent (α := PFile) (·.mtime) 1
        (withCopy.filter (idShaped ∘ (·.file.name)))).2.2 (session s1 1)
      have hf : withCopy.filter (idShaped ∘ (fun p : PFile => p.file.name)) = [session s1 1] := by
        decide +kernel
      rw [hf] at h ⊢
      rcases List.mem_append.mp (h.mp (by simp)) with h' | h'
      · exact h'
      · simp [pruned] at h')
  · exact List.mem_append_left _ (by
      have h := (prune_keeps_most_recent (α := PFile) (·.mtime) 1
        (withBackup.filter (idShaped ∘ (·.file.name)))).2.2 (session s1 1)
      have hf : withBackup.filter (idShaped ∘ (fun p : PFile => p.file.name)) = [session s1 1] := by
        decide +kernel
      rw [hf] at h ⊢
      rcases List.mem_append.mp (h.mp (by simp)) with h' | h'
      · exact h'
      · simp [pruned] at h')

end AutoSE.Decisions.D176
