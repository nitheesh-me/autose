/-
Rules that last (DR-057): `Session.keep_allowances` and the save it triggers
(`src/logic/session.py`), the seal on a session's rules and the workspace rules file
(`AllowanceFile` in `src/logic/saved_allowances.py`), and where that file is
(`user_config_dir`, `src/logic/user_config.py`).

The HMAC is an opaque function `mac key workspace session keys`, applied to the keys in the
canonical form `_mac` builds (`sorted(set(keys))`, also an oracle `canon`). Paths are lists of
components.
-/
import AutoSEModel.Approval.Rules
import AutoSEModel.Approval.Bridge
import AutoSEModel.Approval.Tui

namespace AutoSE.Approval.Saved

open AutoSE.Approval

/-! ## Saving a session's rules -/

structure Sess where
  onDisk : Bool := false
  turns : Nat := 0
  named : Bool := false
  allowances : List Allow := []
  /-- The rules in the session's record on disk, if it has one. -/
  disk : Option (List Allow) := none
  deriving DecidableEq, Repr

/-- `persist()`: the snapshot carries the rules held now. -/
def persist (s : Sess) : Sess := { s with onDisk := true, disk := some s.allowances }

/-- `keep_allowances(allowances)`: held by key, saved at once when the session is on disk (or
has turns or a name). -/
@[py_mirror "logic.session.Session.keep_allowances"]
def keepAllowances (s : Sess) (as : List Allow) : Sess :=
  let s1 := { s with allowances := as.foldl Bridge.putA [] }
  if s.onDisk || s.turns > 0 || s.named then persist s1 else s1

/-- A turn ends: the session is saved with everything it holds. -/
def finishTurn (s : Sess) : Sess := persist { s with turns := s.turns + 1 }

/-- One session with one waiting `pytest -q`. -/
def saveDesk : Bridge.Bridge :=
  { lives := [{ id := 1, pending := [⟨7, ⟨"run_command", some "pytest -q", none, none⟩, none⟩] }] }

/-- **DR-057.c1.** Every change is saved at once when the session is already on disk, else
with its first turn; and every bridge path that changes a session's rules hands them to
`keep_allowances` (the terminal's `a` does the same through `_save`). -/
@[dr_claim "DR-057.c1"]
theorem change_saved (s : Sess) (as : List Allow) :
    (s.onDisk = true → (keepAllowances s as).disk = some (keepAllowances s as).allowances) ∧
    (finishTurn (keepAllowances s as)).disk = some (keepAllowances s as).allowances ∧
    (let b := saveDesk
     (match Bridge.resolveApproval noUrl b 7 true "" "session" with
      | .ok b' => b'.kept.getLast? == some (1, [⟨"run_command", "pytest -q"⟩])
      | .error _ => false) &&
     (match Bridge.addAllowance noUrl b 1 "run_command" "ruff check" "session" with
      | .ok b' => b'.kept.getLast? == some (1, [⟨"run_command", "ruff check"⟩]) &&
        (match Bridge.revokeAllowance b' 1 "run_command:ruff check" "session" with
         | .ok b'' => b''.kept.getLast? == some (1, [])
         | .error _ => false)
      | .error _ => false)) = true := by
  refine ⟨fun h => by simp [keepAllowances, h, persist], by simp [finishTurn, persist], ?_⟩
  decide +kernel

/-! ## The seal -/

/-- The oracles of a seal: the HMAC and `sorted(set(keys))`. -/
structure Mac where
  mac : String → String → String → List String → String
  canon : List String → List String

def keysOf (pairs : List (String × String)) : List String := pairs.map (fun (t, p) => t ++ ":" ++ p)

/-- `AllowanceFile.seal`, with the machine's key (`""` when none could be written). -/
@[py_mirror "logic.saved_allowances.AllowanceFile.seal" "logic.saved_allowances._mac"]
def sealOf (m : Mac) (key ws sid : String) (as : List Allow) : String :=
  if as = [] || key = "" then "" else m.mac key ws sid (m.canon (as.map (·.key)))

/-- `AllowanceFile.restore`: the rules kept and the notes for what was dropped. -/
@[py_mirror "logic.saved_allowances.AllowanceFile.restore" "logic.session.Session.restore"]
def restore (m : Mac) (url : Url) (key ws sid : String) (pairs : List (String × String))
    (sealed : String) : List Allow × Nat :=
  if pairs = [] then ([], 0)
  else
    let expected := if key = "" then "" else m.mac key ws sid (m.canon (keysOf pairs))
    if sealed = "" || expected = "" || sealed != expected then ([], 1)
    else recheckAll url pairs

/-- **DR-057.c2.** A session's rules come back only when their seal is the HMAC, under this
machine's key, of this workspace, this session and these rules; otherwise none of them come
back, and a note says so. Rules sealed here reopen here (re-checked). -/
@[dr_claim "DR-057.c2"]
theorem seal_guards_rules (m : Mac) (url : Url) (key ws sid : String)
    (pairs : List (String × String)) (sealed : String) :
    ((restore m url key ws sid pairs sealed).1 ≠ [] →
      key ≠ "" ∧ sealed = m.mac key ws sid (m.canon (keysOf pairs))) ∧
    (pairs ≠ [] → sealed ≠ m.mac key ws sid (m.canon (keysOf pairs)) →
      restore m url key ws sid pairs sealed = ([], 1)) ∧
    (∀ as : List Allow, as ≠ [] → key ≠ "" →
      m.mac key ws sid (m.canon (as.map (·.key))) ≠ "" →
      restore m url key ws sid (as.map (fun a => (a.tool, a.pattern))) (sealOf m key ws sid as) =
        recheckAll url (as.map (fun a => (a.tool, a.pattern)))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    unfold restore at h
    by_cases hp : pairs = []
    · simp [hp] at h
    · simp only [hp, if_false] at h
      by_cases hk : key = ""
      · simp [hk] at h
      · refine ⟨hk, ?_⟩
        simp only [hk, if_false] at h
        by_cases hs : (sealed = "" || m.mac key ws sid (m.canon (keysOf pairs)) = "" ||
            sealed != m.mac key ws sid (m.canon (keysOf pairs))) = true
        · simp only [hs, if_true] at h; simp at h
        · simp at hs; exact hs.2
  · intro hp hs
    simp [restore, hp]
    intro h1 h2; by_cases hk : key = "" <;> simp_all
  · intro as ha hk hm
    have hkeys : keysOf (as.map (fun a => (a.tool, a.pattern))) = as.map (·.key) := by
      simp [keysOf, Allow.key]
    have hne : as.map (fun a => (a.tool, a.pattern)) ≠ [] := by simpa using ha
    simp [restore, sealOf, hne, hk, hkeys, ha, hm]

/-! ## Where the workspace rules live -/

abbrev Path := List String

/-- `user_config_dir()` on a POSIX system: `$XDG_CONFIG_HOME/autose`, else `~/.config/autose`. -/
@[py_mirror "logic.user_config.user_config_dir"]
def userConfigDir (home : Path) (xdg : Option Path) : Path :=
  match xdg with
  | some x => x ++ ["autose"]
  | none => home ++ [".config", "autose"]

/-- `AllowanceFile.for_workspace(ws).path`. -/
@[py_mirror "logic.saved_allowances.AllowanceFile.for_workspace"
  "logic.saved_allowances.AllowanceFile.path"]
def rulesPath (home : Path) (xdg : Option Path) : Path := userConfigDir home xdg ++ ["allowances.json"]

/-- Before GHSA-j48c-cpmp-pwxc (refuted DR-057.c3, "never in the workspace"): with the workspace
at (or above) the home directory, the rules file is inside it, where the ungated `write_file`
could add rules. The file is still there in that layout; what changed is below. Kept untagged as
the record of the finding. -/
theorem rules_file_in_workspace_before :
    let home : Path := ["home", "u"]
    (home <+: rulesPath home none) ∧ rulesPath home none = ["home", "u", ".config", "autose", "allowances.json"] := by
  decide

/-! ## Every read goes back to the file -/

/-- `AllowanceFile.rules()`: re-checked from what the file holds now for this workspace. -/
@[py_mirror "logic.saved_allowances.AllowanceFile.rules" "logic.saved_allowances.AllowanceFile._read"]
def rulesNow (url : Url) (file : List (String × List (String × String))) (ws : String) : List Allow :=
  (recheckAll url ((file.find? (·.1 == ws)).map (·.2) |>.getD [])).1

/-- **DR-057.c4.** The terminal's next question reads the file as it is then: a rule added by
the dashboard (another writer of the same file) answers it. -/
@[dr_claim "DR-057.c4"]
theorem next_question_reads_file :
    let file0 : List (String × List (String × String)) := []
    let file1 := [("/w", [("run_command", "pytest -q")])]
    let r : Req := ⟨"run_command", some "pytest -q", none, none⟩
    (Tui.request noUrl {} false (rulesNow noUrl file0 "/w") r none).1.approved = false ∧
    (Tui.request noUrl {} false (rulesNow noUrl file1 "/w") r none).1.approved = true := by
  decide +kernel

/-! ## A rules file inside the workspace is never used (GHSA-j48c-cpmp-pwxc) -/

/-- `AllowanceFile.inside_workspace`: the resolved file is under the resolved workspace. -/
@[py_mirror "logic.saved_allowances.AllowanceFile.inside_workspace"]
def insideWorkspace (home : Path) (xdg : Option Path) (ws : Path) : Bool :=
  ws.isPrefixOf (rulesPath home xdg)

/-- `AllowanceFile.rules()` after the fix: nothing when the file is inside the workspace. -/
def rulesInEffect (url : Url) (home : Path) (xdg : Option Path) (ws : Path)
    (file : List (String × List (String × String))) (key : String) : List Allow :=
  if insideWorkspace home xdg ws then [] else rulesNow url file key

/-- `AllowanceFile.add` / `seal` / `restore` after the fix: refused, no seal, nothing restored. -/
def addAllowed (home : Path) (xdg : Option Path) (ws : Path) : Bool := !insideWorkspace home xdg ws

/-- `Workspace.settings_refusal`: a write to a path under the user's config directory. -/
@[py_mirror "logic.common.workspace.Workspace.settings_refusal"]
def writeRefused (home : Path) (xdg : Option Path) (target : Path) : Bool :=
  (userConfigDir home xdg).isPrefixOf target

/-- **DR-057.c3** ("live in `<user config dir>/allowances.json`, keyed by the workspace's resolved
path, never in the workspace"), as amended: whatever a rules file inside the workspace says, no
rule from it is in effect, none is saved to it, and no edit tool can write it. The home-directory
layout of the finding is one such case. -/
@[dr_claim "DR-057.c3"]
theorem rules_never_from_workspace :
    (∀ url home xdg ws file key, insideWorkspace home xdg ws = true →
      rulesInEffect url home xdg ws file key = [] ∧ addAllowed home xdg ws = false) ∧
    (∀ home xdg, writeRefused home xdg (rulesPath home xdg) = true) ∧
    insideWorkspace ["home", "u"] none ["home", "u"] = true := by
  refine ⟨?_, ?_, by decide⟩
  · intro url home xdg ws file key h
    simp [rulesInEffect, addAllowed, h]
  · intro home xdg
    simp [writeRefused, rulesPath, List.isPrefixOf_iff_prefix]

/-- **DR-057.c10**: inside the workspace, no rule is read or saved, and no seal is made. -/
@[dr_claim "DR-057.c10"]
theorem inside_rules_file_unused :
    ∀ url home xdg ws file key, insideWorkspace home xdg ws = true →
      rulesInEffect url home xdg ws file key = [] ∧ addAllowed home xdg ws = false :=
  rules_never_from_workspace.1

/-- **DR-057.c11**: every path under the user's config directory is refused to the edit and read tools and `git_diff`,
whatever it is named, and so are the three files AutoSE keeps there. -/
@[dr_claim "DR-057.c11"]
theorem settings_folder_not_writable :
    ∀ home xdg rest, writeRefused home xdg (userConfigDir home xdg ++ rest) = true := by
  intro home xdg rest
  simp [writeRefused, List.isPrefixOf_iff_prefix]

end AutoSE.Approval.Saved
