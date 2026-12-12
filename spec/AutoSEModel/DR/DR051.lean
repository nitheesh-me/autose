/-
DR-051: A Read-Only Files View in the Dashboard.

Every rule of the DR as a named `Prop` over the browse model (`AutoSEModel.Dashboard.Facts`), the
listing model (`AutoSEModel.Tools.Listing`) and `keepChecks` below (`_keep_checks`), each quoting
the sentence it states, and the headline `spec`.

Not modelled here (out of scope in `spec/claims/DR-051.toml`): Watch's polling and the file links
on the page, which happen in the browser and wait for the dashboard page model; the consequences
stated as trade-offs.
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Tools.Listing
import AutoSEModel.Staged

namespace AutoSE.DR.DR_051
open AutoSE.Dashboard.Facts

/-- "It is **read-only**. Nothing in it writes, renames or deletes." -/
def readOnly : Prop :=
  ["write", "write_text", "write_bytes", "unlink", "rename", "replace", "rmdir", "mkdir",
   "remove", "touch", "chmod"].all (· ∉ browseCalls) = true ∧ browseOpenModes = ["rb"]

/-- "Reads go through `Workspace.resolve`, the boundary every tool uses: a path outside the
root, or a symlink whose target is outside it, is refused (403)." -/
def outsideRefused : Prop := readFile .escapes = .error 403 ∧ "resolve" ∈ browseCalls

/-- "The folders the tools never walk (`.git`, `.venv`, `node_modules`, caches, `.autose`) are
neither listed nor read." -/
def skippedFolders : Prop :=
  ∀ (files : List (List String)) (p : List String) (d : String),
    d ∈ skipDirectories → d ∈ p.dropLast →
    p ∉ Dashboard.Facts.listed files ∧ ∀ f, readFile (.inside p f) = .error 403

/-- "A file is shown up to 1 MB; a binary file is reported, not shown. A listing stops at 5,000
files." -/
def caps : Prop :=
  ∀ (size : Nat) (data : List Nat) (files : List (List String)),
    (show_ size data).text.length ≤ maxShown ∧
    ((show_ size data).binary = true → (show_ size data).text = []) ∧
    (Dashboard.Facts.listed files).length ≤ 5000

/-- The amendment: "`list_files` now refuses a `pattern` that is absolute (`/…`, `\…`) or holds a
`..` part, and lists an entry only when the folder it is in lands inside the workspace;
`search_files` does not read a symlinked file whose target is outside it." -/
def toolsStayInside : Prop :=
  (∀ {α β : Type} (folderOf : α → β) (inside : β → Bool) (pattern : List Char)
      (found shown : List α), Tools.Listing.listed folderOf inside pattern found = some shown →
      Tools.Listing.patternEscapes pattern = false ∧ ∀ m ∈ shown, inside (folderOf m) = true) ∧
  (∀ {α : Type} (isLink contains : α → Bool) (files : List α),
      ∀ f ∈ Tools.Listing.searched isLink contains files, isLink f = true → contains f = true)

/-- "A link is still listed by name, and a `..` part is refused even where it would land inside
again.": an entry whose folder is inside is listed whatever it is, and `src/../src/*` is
refused. -/
def linksListedDotDotRefused : Prop :=
  (∀ {α β : Type} (folderOf : α → β) (inside : β → Bool) (pattern : List Char) (found : List α),
      Tools.Listing.patternEscapes pattern = false → ∀ m ∈ found, inside (folderOf m) = true →
      ∃ shown, Tools.Listing.listed folderOf inside pattern found = some shown ∧ m ∈ shown) ∧
  Tools.Listing.patternEscapes "src/../src/*".toList = true

/-- An entry of `.autose-scratch`, as `_keep_checks` meets it. -/
structure Entry where
  name : String
  link : Bool
  file : Bool
  size : Nat
  /-- `read_inside(..., strict=True)` gave the text (it refuses a file swapped for a link). -/
  readable : Bool := true
  deriving DecidableEq, Repr

/-- `EARLIER_CHECK_PREFIX`, `_MAX_KEPT_CHECKS`, `_MAX_KEPT_CHECK_BYTES`. -/
def earlierPrefix : String := "earlier_"
def maxKept : Nat := 40
def maxKeptBytes : Nat := 64000

/-- `_keep_checks`: the names kept after the existing *kept*, from the scratch directory's
entries in name order. Nothing when the scratch directory is a link or is not a directory. -/
@[py_mirror "logic.workflows.staged._keep_checks"]
def keepChecks (scratchLink isDir : Bool) (entries : List Entry) (kept : List String) :
    List String :=
  if scratchLink || !isDir then kept
  else entries.foldl (fun acc e =>
    if e.link || !e.file || e.name.startsWith earlierPrefix then acc
    else if e.size > maxKeptBytes then acc
    else if !acc.contains e.name && acc.length ≥ maxKept then acc
    else if e.readable then (if acc.contains e.name then acc else acc ++ [e.name]) else acc) kept

/-- An entry `_keep_checks` may keep: not a link, a file, not an `earlier_` copy, under the size
cap, and readable. -/
def eligible (e : Entry) : Bool :=
  !e.link && e.file && !e.name.startsWith earlierPrefix && decide (e.size ≤ maxKeptBytes) &&
    e.readable

/-- `keepChecks` is `Staged.keepNames` on the eligible entries' names: the run model's oracle
(`Obs.wrote`) is those names. -/
theorem keepChecks_step (acc : List String) (e : Entry) :
    (if (e.link || !e.file || e.name.startsWith earlierPrefix) = true then acc
     else if e.size > maxKeptBytes then acc
     else if (!acc.contains e.name && decide (acc.length ≥ maxKept)) = true then acc
     else if e.readable = true then (if acc.contains e.name = true then acc else acc ++ [e.name])
     else acc) =
    (if eligible e then
      (if acc.contains e.name = true then acc
       else if acc.length ≥ Staged.maxKeptChecks then acc else acc ++ [e.name])
     else acc) := by
  rcases e with ⟨n, l, f, sz, r⟩
  simp only [eligible, maxKept, Staged.maxKeptChecks]
  by_cases hp : n.startsWith earlierPrefix = true <;> by_cases hs : sz ≤ maxKeptBytes <;>
    by_cases hc : acc.contains n = true <;> by_cases h40 : acc.length ≥ 40 <;>
    cases l <;> cases f <;> cases r <;> simp_all <;> omega

theorem keepChecks_eq_keepNames (entries : List Entry) (kept : List String) :
    keepChecks false true entries kept =
      Staged.keepNames kept ((entries.filter eligible).map (·.name)) := by
  unfold keepChecks Staged.keepNames
  simp only [Bool.false_or, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  induction entries generalizing kept with
  | nil => rfl
  | cons e es ih =>
    simp only [List.foldl_cons, List.filter_cons]
    rw [keepChecks_step]
    by_cases he : eligible e = true
    · simp only [he, ↓reduceIte, List.map_cons, List.foldl_cons]; exact ih _
    · simp only [he, Bool.false_eq_true, ↓reduceIte]; exact ih _

/-- The amendment: "The Validate stage's kept check scripts (`_keep_checks`) skip a link for the
same reason." -/
def keptChecksSkipLinks : Prop :=
  ∀ sl d entries kept n, n ∈ keepChecks sl d entries kept → n ∉ kept →
    ∃ e ∈ entries, e.name = n ∧ e.link = false

/-- DR-051 decides that the dashboard shows the workspace read-only, through the same boundary
the tools use and with their skipped folders and caps, and (amended) that the tools themselves do
not list or read past it. -/
def spec : Prop :=
  readOnly ∧ outsideRefused ∧ skippedFolders ∧ caps ∧ toolsStayInside ∧
  linksListedDotDotRefused ∧ keptChecksSkipLinks

theorem kept_checks_skip_links : keptChecksSkipLinks := by
  intro sl d entries kept n hn hk
  unfold keepChecks at hn
  split at hn
  · exact absurd hn hk
  · suffices ∀ (es : List Entry) (acc : List String), n ∈ es.foldl (fun acc e =>
        if e.link || !e.file || e.name.startsWith earlierPrefix then acc
        else if e.size > maxKeptBytes then acc
        else if !acc.contains e.name && acc.length ≥ maxKept then acc
        else if e.readable then (if acc.contains e.name then acc else acc ++ [e.name])
        else acc) acc → n ∉ acc → ∃ e ∈ es, e.name = n ∧ e.link = false from this _ _ hn hk
    intro es
    induction es with
    | nil => intro acc h h'; exact absurd h h'
    | cons e es ih =>
      intro acc h h'
      simp only [List.foldl_cons] at h
      by_cases hn' : n ∈ (if e.link || !e.file || e.name.startsWith earlierPrefix then acc
          else if e.size > maxKeptBytes then acc
          else if !acc.contains e.name && acc.length ≥ maxKept then acc
          else if e.readable then (if acc.contains e.name then acc else acc ++ [e.name])
          else acc)
      · refine ⟨e, List.mem_cons_self .., ?_⟩
        split at hn'
        · exact absurd hn' h'
        · split at hn'
          · exact absurd hn' h'
          · split at hn'
            · exact absurd hn' h'
            · rename_i h1 _ _
              split at hn'
              · split at hn'
                · exact absurd hn' h'
                · simp at hn'
                  rcases hn' with hn' | hn'
                  · exact absurd hn' h'
                  · simp at h1; exact ⟨hn'.symm, h1.1.1⟩
              · exact absurd hn' h'
      · obtain ⟨e', he', h1, h2⟩ := ih _ h hn'
        exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩

/-- **DR-051.c911.** A link is still listed by name; a `..` part is refused even where it would
land inside again. -/
@[dr_claim "DR-051.c911"]
theorem links_listed_dotdot_refused : linksListedDotDotRefused := by
  refine ⟨fun folderOf inside pattern found hp m hm hi => ?_, by decide⟩
  exact ⟨found.filter fun m => inside (folderOf m), by simp [Tools.Listing.listed, hp],
    List.mem_filter.mpr ⟨hm, hi⟩⟩

/-- **DR-051.c912.** `_keep_checks` keeps no link. -/
@[dr_claim "DR-051.c912"]
theorem kept_checks_skip_links_claim : keptChecksSkipLinks := kept_checks_skip_links

/-- **DR-051**, the headline, as amended. -/
@[dr_claim "DR-051"]
theorem holds : spec :=
  ⟨files_view_read_only, outside_refused, skipped_folders, fun s d f => files_caps s d f,
   ⟨Tools.Listing.listing_stays_inside.1, Tools.Listing.listing_stays_inside.2.1⟩,
   links_listed_dotdot_refused, kept_checks_skip_links⟩

end AutoSE.DR.DR_051
