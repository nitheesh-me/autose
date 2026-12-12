/-
The sandbox's mount table (DR-086): `mount_table` and `resolve_mount` in
`src/logic/common/sandbox.py`.

What is modelled exactly:
* `mount_table`: the order of the entries, from the inputs `_policy_inputs` chose;
* `resolve_mount`: the last entry whose path is the path or one of its parents, compared by
  whole components (`_under`).

What is abstracted:
* a path is its components after `/` (`/` is `[]`), already absolute, normalised and with its
  links followed, as `_policy_inputs` hands them over and as the kernel resolves a path inside
  the mount namespace;
* which paths exist on the machine is an input: the lists are the ones that did;
* what bubblewrap and the kernel do with each kind of entry is the meaning given below
  (`persists`, `showsMachine`): a bind mount of the workspace is the only place a write reaches
  the machine's disk, a tmpfs and an overlay's upper layer live in memory and go with the
  sandbox. The Python tests run the real sandbox to check that meaning.
-/
import AutoSEModel.Trace
import AutoSEModel.SmallModels.Claims

namespace AutoSE.Tools.Sandbox

/-- What an entry gives the path at it and below (`RO`, `RW`, `TMPFS`, `DEV`, `PROC`, `HIDE`,
`OVERLAY` in the Python). -/
inductive Kind where
  | ro | rw | tmpfs | dev | proc | hide | overlay
  deriving DecidableEq, Repr, Inhabited

/-- A path as its components after `/`. -/
abbrev Path := List String

structure Mount where
  kind : Kind
  path : Path
  deriving DecidableEq, Repr, Inhabited

/-- `_under`: *p* is *base* or below it, by whole components. -/
def under (p base : Path) : Bool := base.isPrefixOf p

/-- `mount_table`, in the order the mounts are made. -/
@[py_mirror "logic.common.sandbox.mount_table"]
def mountTable (root : Path) (homes : List Path)
    (tools caches runKeep shown pinned protect hidden : List Path) : List Mount :=
  [⟨.ro, []⟩] ++
  (homes.filter (fun h => !h.isEmpty)).map (fun p => ⟨.tmpfs, p⟩) ++
  tools.map (fun p => ⟨.ro, p⟩) ++
  caches.map (fun p => ⟨.overlay, p⟩) ++
  [⟨.tmpfs, ["run"]⟩] ++
  runKeep.map (fun p => ⟨.ro, p⟩) ++
  [⟨.tmpfs, ["tmp"]⟩, ⟨.tmpfs, ["var", "tmp"]⟩, ⟨.dev, ["dev"]⟩, ⟨.proc, ["proc"]⟩] ++
  shown.map (fun p => ⟨.ro, p⟩) ++
  [⟨.rw, root⟩] ++
  (pinned.filter (fun q => under q root)).map (fun p => ⟨.rw, p⟩) ++
  protect.map (fun p => ⟨.ro, p⟩) ++
  hidden.map (fun p => ⟨.hide, p⟩)

/-- `resolve_mount`: the last entry at the path or above it. -/
@[py_mirror "logic.common.sandbox.resolve_mount"]
def resolveMount : List Mount → Path → Option Mount
  | [], _ => none
  | m :: ms, p =>
    match resolveMount ms p with
    | some r => some r
    | none => if under p m.path then some m else none

/-- A write to a path resolved to this kind stays on the machine's disk after the command. -/
def persists : Kind → Bool
  | .rw => true
  | _ => false

/-- Reading a path resolved to this kind reads the machine's own file. -/
def showsMachine : Kind → Bool
  | .ro | .rw | .overlay => true
  | _ => false

/-- The writes among *writes* that reach the machine's disk under *table*. -/
def persisted (table : List Mount) (writes : List Path) : List Path :=
  writes.filter (fun p => match resolveMount table p with
    | some m => persists m.kind
    | none => false)

/-! ## How resolution works -/

theorem resolve_append (xs ys : List Mount) (p : Path) :
    resolveMount (xs ++ ys) p =
      match resolveMount ys p with
      | some r => some r
      | none => resolveMount xs p := by
  induction xs with
  | nil => cases h : resolveMount ys p <;> simp [resolveMount, h]
  | cons x xs ih =>
    simp only [List.cons_append, resolveMount, ih]
    cases h : resolveMount ys p <;> simp

/-- What resolution returns is an entry of the table, at the path or above it. -/
theorem resolve_mem {t : List Mount} {p : Path} {m : Mount}
    (h : resolveMount t p = some m) : m ∈ t ∧ under p m.path = true := by
  induction t with
  | nil => simp [resolveMount] at h
  | cons x xs ih =>
    simp only [resolveMount] at h
    cases hr : resolveMount xs p with
    | some r =>
      rw [hr] at h
      cases h
      exact ⟨List.mem_cons_of_mem _ (ih hr).1, (ih hr).2⟩
    | none =>
      rw [hr] at h
      by_cases hu : under p x.path = true
      · simp [hu] at h
        subst h
        exact ⟨List.mem_cons_self .., hu⟩
      · simp [hu] at h

/-- When some entry is at the path or above it, resolution finds one. -/
theorem resolve_some {t : List Mount} {p : Path} {x : Mount}
    (hx : x ∈ t) (hu : under p x.path = true) : ∃ m, resolveMount t p = some m := by
  induction t with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [resolveMount]
    cases hr : resolveMount ys p with
    | some r => exact ⟨r, rfl⟩
    | none =>
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨x, by simp [hu]⟩
      · obtain ⟨m, hm⟩ := ih hx'
        rw [hr] at hm
        cases hm

/-- DR-086.2: "A later entry covers an earlier one on its own path and below, so what a path is,
is decided by the last entry at it or above it". An entry put after the whole table decides
every path at it or below it, whatever came before. -/
@[dr_claim "DR-086.c2"]
theorem later_entry_decides (t : List Mount) (m : Mount) (p : Path) (h : under p m.path = true) :
    resolveMount (t ++ [m]) p = some m := by
  rw [resolve_append]
  simp [resolveMount, h]

/-- Every path is decided by some entry: the table starts with `/`. -/
theorem every_path_resolves (root : Path) (homes : List Path)
    (tools caches runKeep shown pinned protect hidden : List Path) (p : Path) :
    ∃ m, resolveMount (mountTable root homes tools caches runKeep shown pinned protect hidden) p =
      some m :=
  resolve_some (x := ⟨.ro, []⟩) (by simp [mountTable]) (by simp [under])

/-! ## What a command can write -/

theorem kind_of_map {k : Kind} {l : List Path} {m : Mount}
    (h : m ∈ l.map (fun p => (⟨k, p⟩ : Mount))) : m.kind = k ∧ m.path ∈ l := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
  exact ⟨rfl, hq⟩

theorem under_trans {p q r : Path} (h1 : under p q = true) (h2 : under q r = true) :
    under p r = true := by
  simp only [under, List.isPrefixOf_iff_prefix] at *
  exact h2.trans h1

/-- The read-write entries of the table are the workspace and, pinned as mount points of their
own, paths inside it. -/
theorem rw_entry_under_root {root : Path} {homes : List Path}
    {tools caches runKeep shown pinned protect hidden : List Path} {m : Mount}
    (hm : m ∈ mountTable root homes tools caches runKeep shown pinned protect hidden)
    (hk : m.kind = .rw) : under m.path root = true := by
  simp only [mountTable, List.mem_append] at hm
  rcases hm with (((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · simp at h; subst h; cases hk
  · rw [(kind_of_map h).1] at hk; cases hk
  · rw [(kind_of_map h).1] at hk; cases hk
  · rw [(kind_of_map h).1] at hk; cases hk
  · simp at h; subst h; cases hk
  · rw [(kind_of_map h).1] at hk; cases hk
  · simp at h; rcases h with rfl | rfl | rfl | rfl <;> cases hk
  · rw [(kind_of_map h).1] at hk; cases hk
  · simp at h; subst h; simp [under]
  · exact (List.mem_filter.mp (kind_of_map h).2).2
  · rw [(kind_of_map h).1] at hk; cases hk
  · rw [(kind_of_map h).1] at hk; cases hk

/-- DR-086.2.8: "The workspace read-write. It is the only read-write entry." (`.git` inside it is
pinned read-write as a mount point of its own, which is still the workspace.) Any path the
sandbox lets a command write to the machine's disk is the workspace or below it, whatever the
machine holds (the lists) and wherever the workspace is. -/
@[dr_claim "DR-086.c1"]
theorem write_persists_only_in_workspace (root : Path) (homes : List Path)
    (tools caches runKeep shown pinned protect hidden : List Path) (p : Path) (m : Mount)
    (h : resolveMount (mountTable root homes tools caches runKeep shown pinned protect hidden) p =
      some m)
    (hp : persists m.kind = true) : under p root = true := by
  obtain ⟨hmem, hu⟩ := resolve_mem h
  have hk : m.kind = .rw := by cases hm : m.kind <;> simp_all [persists]
  exact under_trans hu (rw_entry_under_root hmem hk)

/-- DR-086.2.10: "Secrets hidden, wherever they are and last, so no entry above can show them
again". A path at or below a hidden one is hidden, whatever any other entry says, including the
workspace's when the secret lies inside it. -/
@[dr_claim "DR-086.c3"]
theorem hidden_stays_hidden (root : Path) (homes : List Path)
    (tools caches runKeep shown pinned protect hidden : List Path) (s p : Path)
    (hs : s ∈ hidden) (hp : under p s = true) :
    (resolveMount (mountTable root homes tools caches runKeep shown pinned protect hidden) p).map
      (·.kind) = some .hide := by
  have hsplit : mountTable root homes tools caches runKeep shown pinned protect hidden =
      ([⟨.ro, []⟩] ++
        (homes.filter (fun h => !h.isEmpty)).map (fun p => ⟨.tmpfs, p⟩) ++
        tools.map (fun p => ⟨.ro, p⟩) ++
        caches.map (fun p => ⟨.overlay, p⟩) ++
        [⟨.tmpfs, ["run"]⟩] ++
        runKeep.map (fun p => ⟨.ro, p⟩) ++
        [⟨.tmpfs, ["tmp"]⟩, ⟨.tmpfs, ["var", "tmp"]⟩, ⟨.dev, ["dev"]⟩, ⟨.proc, ["proc"]⟩] ++
        shown.map (fun p => ⟨.ro, p⟩) ++
        [⟨.rw, root⟩] ++ (pinned.filter (fun q => under q root)).map (fun p => ⟨.rw, p⟩) ++
        protect.map (fun p => ⟨.ro, p⟩)) ++ hidden.map (fun p => ⟨.hide, p⟩) := rfl
  rw [hsplit, resolve_append]
  obtain ⟨m, hm⟩ := resolve_some (t := hidden.map (fun p => (⟨.hide, p⟩ : Mount)))
    (x := ⟨.hide, s⟩) (List.mem_map.mpr ⟨s, hs, rfl⟩) hp
  rw [hm]
  obtain ⟨hmem, _⟩ := resolve_mem hm
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hmem
  rfl

/-- DR-086.2.2: "The home directory replaced by an empty directory in memory." A path under
a home directory (`$HOME`, or the account's own) that no later entry names is an empty stand-in,
not the machine's file. -/
@[dr_claim "DR-086.c4"]
theorem home_is_a_stand_in (root : Path) (homes tools caches runKeep shown pinned protect hidden : List Path)
    (h p : Path) (hh : h ∈ homes) (hne : h ≠ []) (hp : under p h = true)
    (hnot : ∀ q ∈ tools ++ caches ++ runKeep ++ shown ++ [root] ++ pinned ++ protect ++ hidden ++
      [["run"], ["tmp"], ["var", "tmp"], ["dev"], ["proc"]], under p q = false) :
    (resolveMount (mountTable root homes tools caches runKeep shown pinned protect hidden)
      p).map (·.kind) = some .tmpfs := by
  have hsplit : mountTable root homes tools caches runKeep shown pinned protect hidden =
      ([⟨.ro, []⟩] ++ (homes.filter (fun h => !h.isEmpty)).map (fun p => ⟨.tmpfs, p⟩)) ++
      (tools.map (fun p => ⟨.ro, p⟩) ++ caches.map (fun p => ⟨.overlay, p⟩) ++
        [⟨.tmpfs, ["run"]⟩] ++ runKeep.map (fun p => ⟨.ro, p⟩) ++
        [⟨.tmpfs, ["tmp"]⟩, ⟨.tmpfs, ["var", "tmp"]⟩, ⟨.dev, ["dev"]⟩, ⟨.proc, ["proc"]⟩] ++
        shown.map (fun p => ⟨.ro, p⟩) ++ [⟨.rw, root⟩] ++ (pinned.filter (fun q => under q root)).map (fun p => ⟨.rw, p⟩) ++
        protect.map (fun p => ⟨.ro, p⟩) ++ hidden.map (fun p => ⟨.hide, p⟩)) := by
    simp [mountTable]
  rw [hsplit, resolve_append]
  cases hr : resolveMount (tools.map (fun p => ⟨.ro, p⟩) ++ caches.map (fun p => ⟨.overlay, p⟩) ++
        [⟨.tmpfs, ["run"]⟩] ++ runKeep.map (fun p => ⟨.ro, p⟩) ++
        [⟨.tmpfs, ["tmp"]⟩, ⟨.tmpfs, ["var", "tmp"]⟩, ⟨.dev, ["dev"]⟩, ⟨.proc, ["proc"]⟩] ++
        shown.map (fun p => ⟨.ro, p⟩) ++ [⟨.rw, root⟩] ++ (pinned.filter (fun q => under q root)).map (fun p => ⟨.rw, p⟩) ++
        protect.map (fun p => ⟨.ro, p⟩) ++ hidden.map (fun p => ⟨.hide, p⟩)) p with
  | some r =>
    exfalso
    obtain ⟨hrm, hru⟩ := resolve_mem hr
    have hq : r.path ∈ tools ++ caches ++ runKeep ++ shown ++ [root] ++ pinned ++ protect ++
        hidden ++ [["run"], ["tmp"], ["var", "tmp"], ["dev"], ["proc"]] := by
      simp only [List.mem_append] at hrm
      rcases hrm with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
      · simp [(kind_of_map h).2]
      · simp [(kind_of_map h).2]
      · simp at h; subst h; simp
      · simp [(kind_of_map h).2]
      · simp at h; rcases h with rfl | rfl | rfl | rfl <;> simp
      · simp [(kind_of_map h).2]
      · simp at h; subst h; simp
      · simp [(List.mem_filter.mp (kind_of_map h).2).1]
      · simp [(kind_of_map h).2]
      · simp [(kind_of_map h).2]
    have := hnot _ hq
    rw [hru] at this
    cases this
  | none =>
    simp only
    rw [resolve_append]
    have hmem : (⟨.tmpfs, h⟩ : Mount) ∈
        (homes.filter (fun h => !h.isEmpty)).map (fun p => (⟨.tmpfs, p⟩ : Mount)) := by
      refine List.mem_map.mpr ⟨h, ?_, rfl⟩
      cases h with
      | nil => exact absurd rfl hne
      | cons _ _ => simp [List.mem_filter, hh]
    obtain ⟨m, hm⟩ := resolve_some hmem hp
    rw [hm]
    obtain ⟨hmm, _⟩ := resolve_mem hm
    simp [(kind_of_map hmm).1]

/-! ## DR-084's confinement, given the sandbox -/

/-- DR-086 (consequence): "The shapes the shell check missed have no effect outside the
workspace any more where the sandbox runs". Whatever a command is, and whatever the shell check
said of it, every write it makes that reaches the machine's disk is in the workspace: the
command's words decide what it tries to write (*writes*), the table decides what stays. This is
DR-084.c7's "it still refuses paths outside the workspace", for writes, without the shell check
having to recognise anything. -/
@[dr_claim "DR-086.c5"]
theorem confined_whatever_the_command (_words : List String) (writes : List Path) (root : Path)
    (homes : List Path) (tools caches runKeep shown pinned protect hidden : List Path) :
    ∀ p ∈ persisted (mountTable root homes tools caches runKeep shown pinned protect hidden) writes,
      under p root = true := by
  intro p hp
  simp only [persisted, List.mem_filter] at hp
  obtain ⟨_, hk⟩ := hp
  split at hk
  · next m hm => exact write_persists_only_in_workspace _ _ _ _ _ _ _ _ _ _ m hm hk
  · cases hk

/-! ## The escape shapes, in the sandbox

The workspace `/home/me/proj` on a machine with `~/.local/bin` and `~/.cache/uv`, and `~/.ssh`.
-/

def home : Path := ["home", "me"]
def proj : Path := ["home", "me", "proj"]
def table : List Mount :=
  mountTable proj [home] [home ++ [".local", "bin"]] [home ++ [".cache", "uv"]]
    [["run", "systemd", "resolve"]] [] [proj ++ [".git"]] [proj ++ [".git", "config"], proj ++ [".git", "hooks"]]
    [home ++ [".ssh"]]

def kindAt (p : Path) : Option Kind := (resolveMount table p).map (·.kind)

open AutoSE.SmallModels AutoSE.SmallModels.Shell in
/-- Commands the shell check let through, in the sandbox. `sort -o/tmp/out.txt a.txt` passed the
check until GHSA-xh7p-7qm4-2rm3's fix (it is refused now, as the first conjunct says), and in the
sandbox its write would land in the sandbox's own `/tmp`; a write to `~/.bashrc` (a here-document
fed to `sh`) lands in the empty stand-in for the home directory; `cp -t/tmp a.txt` the same as
the first. A read of `~/.ssh/id_ed25519` finds the hidden stand-in; a read of `/etc/hostname`
still reads the machine's file (DR-086, "What still escapes"). -/
example :
    refuse false onMachine (some SmallModels.proj) SmallModels.proj
      ["sort", "-o/tmp/out.txt", "a.txt"] = some .absolute ∧
    kindAt ["tmp", "out.txt"] = some .tmpfs ∧
    kindAt (home ++ [".bashrc"]) = some .tmpfs ∧
    kindAt (home ++ [".cache", "uv", "x.whl"]) = some .overlay ∧
    kindAt (home ++ [".local", "bin", "uv"]) = some .ro ∧
    kindAt (proj ++ [".git", "hooks", "pre-commit"]) = some .ro ∧
    kindAt (proj ++ ["a.txt"]) = some .rw ∧
    kindAt (home ++ [".ssh", "id_ed25519"]) = some .hide ∧
    kindAt ["etc", "hostname"] = some .ro ∧
    persisted table [["tmp", "out.txt"], home ++ [".bashrc"], ["etc", "passwd"],
      proj ++ ["out.txt"]] = [proj ++ ["out.txt"]] := by
  decide +kernel

end AutoSE.Tools.Sandbox
