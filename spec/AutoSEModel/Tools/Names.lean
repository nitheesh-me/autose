/-
File-name matching ignoring case (`src/logic/common/tools/filesystem.py`, DR-074).

`fnmatch.fnmatchcase` is mirrored for the glob syntax `*`, `?`, `[...]` and `[!...]` (single
characters and ascending ranges); a `[` with no closing `]` is a literal. Python's handling of
descending ranges and of `-` at the ends of a class is not modelled, and the differential test
draws patterns without them. `str.casefold` is an oracle (`fold`).
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.Names

abbrev Text := List Char

inductive Tok where
  | star
  | any
  | lit (c : Char)
  | cls (negated : Bool) (items : List (Char × Char))
  deriving DecidableEq, Repr

/-- The items of a class body: `a-c` is a range, anything else one character. -/
def classItems : Text → List (Char × Char)
  | a :: '-' :: b :: rest => (a, b) :: classItems rest
  | a :: rest => (a, a) :: classItems rest
  | [] => []

/-- Split off a class body at the first `]` that is not the class's first character. -/
def closeClass (body : Text) : Option (Text × Text) :=
  match body with
  | ']' :: rest =>
    match rest.span (· != ']') with
    | (inner, ']' :: after) => some (']' :: inner, after)
    | _ => none
  | _ =>
    match body.span (· != ']') with
    | (inner, ']' :: after) => some (inner, after)
    | _ => none

/-- `fnmatch.translate`, for the syntax described above. -/
def parse (fuel : Nat) (p : Text) : List Tok :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match p with
    | [] => []
    | '*' :: rest => .star :: parse fuel rest
    | '?' :: rest => .any :: parse fuel rest
    | '[' :: rest =>
      let (neg, body) := match rest with
        | '!' :: b => (true, b)
        | b => (false, b)
      match closeClass body with
      | some (inner, after) => .cls neg (classItems inner) :: parse fuel after
      | none => .lit '[' :: parse fuel rest
    | c :: rest => .lit c :: parse fuel rest

def inClass (c : Char) (items : List (Char × Char)) : Bool :=
  items.any (fun r => r.1 ≤ c && c ≤ r.2)

/-- Match a token list against a whole name. -/
def matchToks : List Tok → Text → Bool
  | [], s => s.isEmpty
  | .star :: ts, s =>
    (List.range (s.length + 1)).any (fun i => matchToks ts (s.drop i))
  | .any :: ts, _ :: s => matchToks ts s
  | .lit c :: ts, d :: s => c == d && matchToks ts s
  | .cls neg items :: ts, d :: s => (inClass d items != neg) && matchToks ts s
  | _ :: _, [] => false
termination_by ts => ts.length

/-- `fnmatch.fnmatchcase`. -/
def fnmatchcase (name pat : String) : Bool :=
  matchToks (parse (pat.length + 1) pat.toList) name.toList

/-- `_matches_name`. -/
@[py_mirror "logic.common.tools.filesystem._matches_name"]
def matchesName (fold : String → String) (name pat : String) : Bool :=
  fnmatchcase name pat || fnmatchcase (fold name) (fold pat)

/-- `fnmatch.fnmatch`, which folds through the platform's `os.path.normcase`. -/
def fnmatch (normcase : String → String) (name pat : String) : Bool :=
  fnmatchcase (normcase name) (normcase pat)

/-! ## Fact tables, recomputed from the source by the Python tests -/

/-- Functions in `filesystem.py` that call `_matches_name`. -/
@[py_mirror "logic.common.tools.filesystem.find_files"
  "logic.common.tools.filesystem._search_candidates" "logic.common.tools.filesystem.list_files"]
def matchesNameCallers : List String := ["_search_candidates", "find_files"]

/-- The `fnmatch` functions `_matches_name` calls. -/
def matcherCalls : List String := ["fnmatchcase", "fnmatchcase"]

/-- `_SKIP_DIRECTORIES`, sorted, now and at `40173c9^` (before DR-074). -/
@[py_mirror "logic.common.tools.filesystem._is_skipped" "logic.common.tools.filesystem.search_files"]
def skipDirectories : List String :=
  [".autose", ".eggs", ".git", ".gradle", ".hg", ".ipynb_checkpoints", ".mypy_cache", ".next",
   ".nox", ".nuxt", ".parcel-cache", ".pytest_cache", ".ruff_cache", ".svn", ".tox", ".turbo",
   ".venv", "__pycache__", "node_modules", "site-packages", "venv"]

def skipDirectoriesBefore : List String :=
  [".autose", ".eggs", ".git", ".gradle", ".hg", ".ipynb_checkpoints", ".mypy_cache", ".next",
   ".nox", ".nuxt", ".parcel-cache", ".pytest_cache", ".ruff_cache", ".svn", ".tox", ".turbo",
   ".venv", "__pycache__", "node_modules", "site-packages", "venv"]

/-- The result texts and the `sorted(...)` calls in `filesystem.py`, as source lines (stripped),
now and before DR-074. -/
def resultShapes : List String :=
  [ "matches = sorted(", "matches = sorted(",
    "return f\"No files matching '{pattern}' in {directory}\"",
    "f\"{workspace.display(filepath)}:{number}: {line.rstrip()}\"",
    "return \"\\n\".join(results) if results else f\"No matches for '{text}' in {directory}\"",
    "for filename in sorted(filenames):", "matches = sorted(",
    "return f\"No files matching '{name_pattern}' under {directory}\"" ]

def resultShapesBefore : List String := resultShapes

/-- `_PATH_ARGUMENT_NAMES`. -/
@[py_mirror "logic.common.agent._normalise_path"]
def pathArgumentNames : List String := ["directory", "path"]

/-- `_repeat_key`: path arguments normalised (`normalise` is `_normalise_path`), the rest as
given. -/
@[py_mirror "logic.common.agent.BaseAgent._repeat_key"]
def repeatKey (normalise : String → String) (tool : String) (args : List (String × String)) :
    String × List (String × String) :=
  (tool, args.map fun kv => if kv.1 ∈ pathArgumentNames then (kv.1, normalise kv.2) else kv)

/-! ## Claims -/

/-- DR-074: `_matches_name` is used by `find_files` and by `_search_candidates`. -/
@[dr_claim "DR-074.c1"]
theorem helper_used_by_both : "find_files" ∈ matchesNameCallers ∧
    "_search_candidates" ∈ matchesNameCallers := by decide

/-- DR-074: `list_files` does not use it. -/
@[dr_claim "DR-074.c2"]
theorem list_files_not_covered : "list_files" ∉ matchesNameCallers := by decide

/-- DR-074: both sides are folded: whenever the folded name matches the folded pattern, the name
matches; so `PROBLEMS.md` matches `problems.md`. -/
@[dr_claim "DR-074.c3"]
theorem folded_both_sides (fold : String → String) (name pat : String)
    (h : fnmatchcase (fold name) (fold pat) = true) : matchesName fold name pat = true := by
  simp [matchesName, h]

example : matchesName String.toLower "PROBLEMS.md" "problems.md" = true := by decide +kernel

/-- DR-074: the exact match is kept: folding only adds matches. -/
@[dr_claim "DR-074.c4"]
theorem exact_kept (fold : String → String) (name pat : String)
    (h : fnmatchcase name pat = true) : matchesName fold name pat = true := by
  simp [matchesName, h]

/-- DR-074: `_matches_name` calls only `fnmatchcase`, which takes no platform input, while
`fnmatch` answers differently under the Linux and the Windows `normcase`. -/
@[dr_claim "DR-074.c5"]
theorem platform_independent :
    (∀ c ∈ matcherCalls, c = "fnmatchcase") ∧
      fnmatch id "PROBLEMS.md" "problems.md" = false ∧
      fnmatch String.toLower "PROBLEMS.md" "problems.md" = true := by
  refine ⟨by decide, by decide +kernel, by decide +kernel⟩

/-- DR-074: the skipped directories and the result texts and order are as before DR-074. -/
@[dr_claim "DR-074.c6"]
theorem unchanged_shapes : skipDirectories = skipDirectoriesBefore ∧
    resultShapes = resultShapesBefore := ⟨rfl, rfl⟩

/-- DR-074: name patterns are not normalised by the repeat key, so `find_files("PROBLEMS.md")`
after `find_files("problems.md")` is a new call. -/
@[dr_claim "DR-074.c7"]
theorem pattern_case_is_a_new_call (normalise : String → String) :
    "name_pattern" ∉ pathArgumentNames ∧ "file_pattern" ∉ pathArgumentNames ∧
      repeatKey normalise "find_files" [("name_pattern", "PROBLEMS.md")] ≠
        repeatKey normalise "find_files" [("name_pattern", "problems.md")] := by
  refine ⟨by decide, by decide, ?_⟩
  simp [repeatKey, pathArgumentNames]

end AutoSE.Tools.Names
