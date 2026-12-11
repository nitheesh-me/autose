/-
Bounded, recoverable tool output (`src/logic/common/tool_output.py`, DR-011).

The store's disk is an oracle (`Disk`): whether the directory could be prepared, what already
sits at the artifact's name, and whether a new file could be written. The content hash is an
oracle too (`digest`): the model only needs that it is a function of the tool name, the
arguments and the result. Rotation sees each other artifact as its modification time and the
rank of its file name in Python's string order.
-/
import AutoSEModel.Trace

namespace AutoSE.Tools.Output

abbrev Text := List Char

/-- `TOOL_OUTPUT_DIRECTORY`. -/
def directory : String := ".autose/tool-output"

def safeChar (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z') || ('0' ≤ c && c ≤ '9') ||
    c == '_' || c == '.' || c == '-'

/-- `_UNSAFE_NAME.sub("-", s)`: each run of unsafe characters becomes one `-`. -/
def subUnsafe (inRun : Bool := false) : Text → Text
  | [] => []
  | c :: rest =>
    if safeChar c then c :: subUnsafe false rest
    else if inRun then subUnsafe true rest
    else '-' :: subUnsafe true rest

def stripEnds (t : Text) : Text :=
  let strip := fun (l : Text) => l.dropWhile (fun c => c == '-' || c == '.')
  (strip (strip t).reverse).reverse

/-- `_UNSAFE_NAME.sub("-", tool_name).strip("-.") or "tool"`. -/
def safeName (tool : Text) : Text :=
  match stripEnds (subUnsafe false tool) with
  | [] => "tool".toList
  | s => s

/-- `_artifact_name`: the safe tool name and a digest of the tool, the arguments and the
result. -/
@[py_mirror "logic.common.tool_output.FileToolOutputStore._artifact_name"]
def artifactName {Args : Type} (digest : Text → Args → Text → Text)
    (tool : Text) (args : Args) (result : Text) : Text :=
  safeName tool ++ "-".toList ++ digest tool args result ++ ".txt".toList

/-- What is already at the artifact's path. -/
inductive Existing where
  | nothing | file | symlink | other
  deriving DecidableEq, Repr

structure Disk where
  /-- `_prepare_directory` resolved and created the directory. -/
  prepared : Bool
  existing : Existing
  /-- `_write_new` could create and write the file. -/
  writeOk : Bool
  deriving DecidableEq, Repr

/-- `FileToolOutputStore.save`: the recovery location (or `none`), and whether a file was
written. Every failure the code catches is `none`. -/
@[py_mirror "logic.common.tool_output.FileToolOutputStore.save"]
def save (d : Disk) (name : Text) : Option Text × Bool :=
  if !d.prepared then (none, false)
  else match d.existing with
    | .symlink => (none, false)
    | .other => (none, false)
    | .file => (some (directory.toList ++ ['/'] ++ name), false)
    | .nothing =>
      if d.writeOk then (some (directory.toList ++ ['/'] ++ name), true) else (none, false)

/-- `_ensure_ignored`: the `.gitignore` marker in `.autose/` after the call (`none` when it
could not be written). -/
@[py_mirror "logic.common.tool_output.FileToolOutputStore._ensure_ignored"]
def ensureIgnored (marker : Option Text) (writeOk : Bool) : Option Text :=
  match marker with
  | some m => some m
  | none => if writeOk then some "*\n".toList else none

/-- `NullToolOutputStore.save`. -/
@[py_mirror "logic.common.tool_output.NullToolOutputStore.save"]
def nullSave : Option Text := none

/-! ## The preview -/

def markerText (total : Nat) : Option Text → Text
  | some loc =>
    ("[Output truncated: " ++ toString total ++ " chars total; showing the beginning " ++
      "and the end. Full output saved to ").toList ++ loc ++
      " — read ranges of it with read_file.]".toList
  | none =>
    ("[Output truncated: " ++ toString total ++ " chars total; showing the beginning " ++
      "and the end. The full output could not be saved.]").toList

/-- `MIN_TOOL_OUTPUT_CHARS`: the smallest limit used (#57, decision #170). -/
def minCap : Nat := 300

/-- `BoundedToolOutput.__init__` (and `clamped`): a configured limit `m ≥ 1` after
`count_limit(m, minimum=MIN_TOOL_OUTPUT_CHARS)`. -/
@[py_mirror "logic.common.tool_output.BoundedToolOutput.__init__"
  "logic.common.tool_output.BoundedToolOutput.clamped"]
def floorCap (m : Nat) : Nat := max minCap m

/-- `BoundedToolOutput._preview`: the beginning, the notice and the end, at least one character
of each end even when the notice leaves no room (#57). -/
@[py_mirror "logic.common.tool_output.BoundedToolOutput._preview"]
def preview (maxChars : Nat) (result : Text) (location : Option Text) : Text :=
  let marker := markerText result.length location
  let budget := max 2 (maxChars - marker.length - 4)
  let headSize := (budget + 1) / 2
  let tailSize := budget - headSize
  let tail := if tailSize = 0 then [] else result.drop (result.length - tailSize)
  result.take headSize ++ "\n\n".toList ++ marker ++ "\n\n".toList ++ tail

/-- `_preview` before #57: the budget was what the notice left, down to nothing. -/
def previewBefore (maxChars : Nat) (result : Text) (location : Option Text) : Text :=
  let marker := markerText result.length location
  let budget := maxChars - marker.length - 4
  let headSize := (budget + 1) / 2
  let tailSize := budget - headSize
  let tail := if tailSize = 0 then [] else result.drop (result.length - tailSize)
  result.take headSize ++ "\n\n".toList ++ marker ++ "\n\n".toList ++ tail

/-- `BoundedToolOutput.apply`, the store's answer an oracle input (`saved`). The cap is after
`count_limit`: `none` is unlimited. -/
@[py_mirror "logic.common.tool_output.BoundedToolOutput.apply"]
def apply (maxChars : Option Nat) (saved : Option Text) (result : Text) : Text × Option Text :=
  match maxChars with
  | none => (result, none)
  | some m => if result.length ≤ m then (result, none) else (preview m result saved, saved)

/-- `apply` before #57, over `previewBefore`. -/
def applyBefore (maxChars : Option Nat) (saved : Option Text) (result : Text) :
    Text × Option Text :=
  match maxChars with
  | none => (result, none)
  | some m => if result.length ≤ m then (result, none) else (previewBefore m result saved, saved)

/-! ## Rotation -/

/-- An artifact other than the one just saved: modification time and name rank. -/
abbrev Other := Nat × Nat

/-- `(p.stat().st_mtime_ns, p.name)` compared for `sort(..., reverse=True)`. -/
def newerEq (a b : Other) : Bool := decide (b.1 < a.1 ∨ (b.1 = a.1 ∧ b.2 ≤ a.2))

/-- `FileToolOutputStore._rotate`: the others it keeps and the ones it unlinks. -/
@[py_mirror "logic.common.tool_output.FileToolOutputStore._rotate"]
def rotate (maxArtifacts : Option Nat) (others : List Other) : List Other × List Other :=
  match maxArtifacts with
  | none => (others, [])
  | some m =>
    let sorted := others.mergeSort newerEq
    (sorted.take (m - 1), sorted.drop (m - 1))

/-! ## Claims -/

/-- DR-011: the artifact lives under `.autose/tool-output/`, its name is a function of the
tool, the arguments and the result (so an identical call names the same file), an identical call
whose file is already there writes nothing, and a missing marker is written as `*`. -/
@[dr_claim "DR-011.c1"]
theorem content_addressed {Args : Type} (digest : Text → Args → Text → Text) (d : Disk)
    (tool : Text) (args : Args) (result : Text) :
    (∀ loc, (save d (artifactName digest tool args result)).1 = some loc →
      loc = directory.toList ++ ['/'] ++ artifactName digest tool args result) ∧
    (d.existing = .file → (save d (artifactName digest tool args result)).2 = false) ∧
    (∀ (tool' : Text) (args' : Args) (result' : Text), tool' = tool → args' = args →
      result' = result →
      artifactName digest tool' args' result' = artifactName digest tool args result) ∧
    ensureIgnored none true = some "*\n".toList := by
  refine ⟨?_, ?_, ?_, rfl⟩
  · intro loc h
    unfold save at h
    split at h
    · cases h
    · split at h <;> (try split at h) <;> simp_all
  · intro h; unfold save; simp [h]; split <;> rfl
  · intro _ _ _ h1 h2 h3; subst h1 h2 h3; rfl

/-- The notice sits between the beginning and the end. -/
theorem marker_in_preview (m : Nat) (result : Text) (loc : Option Text) :
    markerText result.length loc <:+: preview m result loc := by
  unfold preview
  exact ⟨_, _, (List.append_assoc _ _ _).symm⟩

/-- The preview is exactly `maxChars` long whenever the cap leaves room for the notice and one
character of each end. -/
theorem preview_length (maxChars : Nat) (result : Text) (loc : Option Text)
    (hroom : (markerText result.length loc).length + 6 ≤ maxChars)
    (hover : maxChars < result.length) :
    (preview maxChars result loc).length = maxChars := by
  unfold preview
  simp only [List.length_append, List.length_take]
  split <;> simp_all <;> omega

/-- DR-011.c2: the preview starts with the result's first character, ends with its last, and
holds the notice (with the path, when there is one), whatever the limit; and it is exactly the
limit long whenever the notice leaves room for one character of each end, which every notice
does at the floor (`notice_fits_floor`). -/
@[dr_claim "DR-011.c2"]
theorem preview_has_both_ends (m : Nat) (result : Text) (loc : Option Text)
    (hover : m < result.length) :
    (preview m result loc).head? = result.head? ∧
    (preview m result loc).getLast? = result.getLast? ∧
    markerText result.length loc <:+: preview m result loc ∧
    ((markerText result.length loc).length + 6 ≤ m → (preview m result loc).length = m) := by
  refine ⟨?_, ?_, marker_in_preview m result loc, fun h => preview_length m result loc h hover⟩
  · unfold preview
    simp only [List.append_assoc, List.head?_append, List.head?_take]
    split
    · omega
    · cases result with
      | nil => simp at hover
      | cons x xs => simp
  · unfold preview
    simp only [List.append_assoc, List.getLast?_append]
    split
    · omega
    · rw [List.getLast?_drop]
      split
      · omega
      · cases hl : result.getLast? <;> simp_all

/-- `markerText`'s length: the total's digits, and 104 characters, or 126 and the path. -/
theorem marker_length (n : Nat) (loc : Option Text) :
    (markerText n loc).length =
      (toString n).length + (match loc with | none => 104 | some l => 126 + l.length) := by
  cases loc <;> simp only [markerText] <;> generalize toString n = s <;>
    simp [String.toList_append, ← String.length_toList] <;> omega

/-- At the floor every notice leaves room: for a result of fewer than 10^20 characters (20
digits) and a saved path of at most 100 characters (`.autose/tool-output/` and the artifact's
name: the tool's safe name, a 16-digit digest and `.txt`). -/
theorem notice_fits_floor (n : Nat) (loc : Option Text) (hn : (toString n).length ≤ 20)
    (hl : ∀ l, loc = some l → l.length ≤ 100) : (markerText n loc).length + 6 ≤ minCap := by
  rw [marker_length]
  cases loc with
  | none => show (toString n).length + 104 + 6 ≤ 300; omega
  | some l => have := hl l rfl; show (toString n).length + (126 + l.length) + 6 ≤ 300; omega

/-- DR-011.c6 and DR-021.c7 (#57, decision #170): the limit used is at least 300 characters, a
smaller configured one raised to it and a larger one kept; at that limit a result longer than it
is previewed within it, with both ends and the notice. -/
@[dr_claim "DR-011.c6" "DR-021.c7"]
theorem limit_at_least_floor (m : Nat) (result : Text) (loc : Option Text)
    (hn : (toString result.length).length ≤ 20) (hl : ∀ l, loc = some l → l.length ≤ 100)
    (hover : floorCap m < result.length) :
    minCap ≤ floorCap m ∧ (minCap ≤ m → floorCap m = m) ∧
    (preview (floorCap m) result loc).length = floorCap m := by
  refine ⟨Nat.le_max_left _ _, fun h => Nat.max_eq_right h, ?_⟩
  apply preview_length _ _ _ _ hover
  have := notice_fits_floor result.length loc hn hl
  have : minCap ≤ floorCap m := Nat.le_max_left _ _
  omega

/-- The #57 witness on the code as it was: a configured cap of 100 was used as given, and a
300-character result was previewed as the notice alone: no character of the result, and longer
than the cap. Untagged: DR-011.c2 is now proved above. -/
theorem small_cap_preview_has_no_head_or_tail :
    let out := (applyBefore (some 100) none (List.replicate 300 '@')).1
    '@' ∉ out ∧ out.length > 100 := by decide +kernel

/-- The same configured cap now: the limit used is 300, and a 300-character result comes back
whole; a 1000-character one is previewed within 300 characters with both ends. -/
example : floorCap 100 = 300 ∧
    (apply (some (floorCap 100)) none (List.replicate 300 '@')).1 = List.replicate 300 '@' ∧
    ((apply (some (floorCap 100)) none (List.replicate 1000 '@')).1.length = 300) := by
  decide +kernel

/-- DR-011: with no store (or a store that failed) an oversized result still comes back, as the
head-and-tail preview with the "could not be saved" notice. -/
@[dr_claim "DR-011.c5"]
theorem save_failure_still_previews (m : Nat) (result : Text) (h : m < result.length) :
    apply (some m) nullSave result = (preview m result none, none) ∧
      markerText result.length none <:+: preview m result none :=
  ⟨by simp [apply, nullSave, Nat.not_le.mpr h], marker_in_preview m result none⟩

theorem newerEq_trans (a b c : Other) (h1 : newerEq a b = true) (h2 : newerEq b c = true) :
    newerEq a c = true := by
  simp [newerEq] at *; omega

theorem newerEq_total (a b : Other) : (newerEq a b || newerEq b a) = true := by
  simp [newerEq]; omega

/-- DR-011: rotation keeps at most `max - 1` other artifacts (so at most `max` with the one just
saved), unlinks only the rest, and every one it unlinks is no newer than every one it keeps. -/
@[dr_claim "DR-011.c3"]
theorem rotation_bounded (m : Nat) (others : List Other) :
    let r := rotate (some m) others
    r.1.length ≤ m - 1 ∧ (r.1 ++ r.2).Perm others ∧
      ∀ k ∈ r.1, ∀ x ∈ r.2, newerEq k x = true := by
  intro r
  have hs := List.pairwise_mergeSort newerEq_trans newerEq_total others
  refine ⟨?_, ?_, ?_⟩
  · simp only [r, rotate, List.length_take]; exact Nat.min_le_left _ _
  · simp only [r, rotate, List.take_append_drop]; exact List.mergeSort_perm _ _
  · intro k hk x hx
    simp only [r, rotate] at hk hx
    rw [← List.take_append_drop (m - 1) (others.mergeSort newerEq)] at hs
    exact (List.pairwise_append.mp hs).2.2 k hk x hx

end AutoSE.Tools.Output
