/-
`list_files`' pattern check and the folder filter, and `search_files`' symlink skip
(`src/logic/common/tools/filesystem.py`), GHSA-3pfj-322f-pvrm.

What is modelled exactly: `_pattern_escapes` on the pattern's characters (POSIX: `Path.is_absolute`
is a leading `/`), and the two filters as the code applies them.

What is abstracted: `glob`/`rglob` and `os.walk` are a list of matches; `workspace.contains` of a
folder or a file, `Path.parent` and `Path.is_symlink` are oracles.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.Listing

/-- `re.split(r"[/\\]", text)`. -/
def splitSeps : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    let rest := splitSeps cs
    if c = '/' || c = '\\' then [] :: rest
    else match rest with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- `_pattern_escapes`. -/
@[py_mirror "logic.common.tools.filesystem._pattern_escapes"]
def patternEscapes (p : List Char) : Bool :=
  p.head? = some '/' || p.head? = some '\\' || (splitSeps p).contains ['.', '.']

/-- What `list_files` returns: a refusal, or the matches whose folder lands inside. -/
@[py_mirror "logic.common.tools.filesystem.list_files"
  "logic.common.tools.filesystem._folder_inside"]
def listed {α β : Type} (folderOf : α → β) (inside : β → Bool) (pattern : List Char)
    (found : List α) : Option (List α) :=
  if patternEscapes pattern then none else some (found.filter fun m => inside (folderOf m))

/-- The files `search_files` reads from its walk. -/
@[py_mirror "logic.common.tools.filesystem.search_files"
  "logic.common.tools.filesystem._read_inside"]
def searched {α : Type} (isLink : α → Bool) (contains : α → Bool) (files : List α) : List α :=
  files.filter fun f => !(isLink f && !contains f)

/-- DR-051 (amended, GHSA-3pfj-322f-pvrm): "`list_files` now refuses a `pattern` that is absolute
(`/…`, `\…`) or holds a `..` part, and lists an entry only when the folder it is in lands inside the
workspace; `search_files` does not read a symlinked file whose target is outside it." -/
@[dr_claim "DR-051.c910"]
theorem listing_stays_inside :
    (∀ {α β : Type} (folderOf : α → β) (inside : β → Bool) (pattern : List Char)
        (found shown : List α), listed folderOf inside pattern found = some shown →
        patternEscapes pattern = false ∧ ∀ m ∈ shown, inside (folderOf m) = true) ∧
    (∀ {α : Type} (isLink contains : α → Bool) (files : List α),
        ∀ f ∈ searched isLink contains files, isLink f = true → contains f = true) ∧
    patternEscapes "../*".toList = true ∧ patternEscapes "sub/../../x/*".toList = true ∧
    patternEscapes "/etc/*".toList = true ∧ patternEscapes "~$*".toList = false ∧
    patternEscapes "..\\x".toList = true ∧
    patternEscapes "*".toList = false ∧ patternEscapes "src/*.py".toList = false ∧
    patternEscapes "**/a..b".toList = false := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide⟩
  · intro α β folderOf inside pattern found shown h
    unfold listed at h
    split at h
    · cases h
    · rename_i hp
      cases h
      refine ⟨by simpa using hp, ?_⟩
      intro m hm
      exact (List.mem_filter.mp hm).2
  · intro α isLink contains files f hf hl
    have := (List.mem_filter.mp hf).2
    simp [hl] at this
    exact this

end AutoSE.Tools.Listing
