/-
DR-086 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import AutoSEModel.Py.Effects
import AutoSEModel.Py.ValueLemmas
import PyExtracted.Src.Logic.Common.Sandbox

namespace AutoSE.DR.DR_086

/-- "Toolchains under it shown again read-only, when they exist" (DR-086.c13): the list the record
gives is the code's `HOME_TOOLS`, in its order. -/
@[dr_claim "DR-086.c13"]
theorem toolchains_are_the_listed :
    Py.«logic».«common».«sandbox».«HOME_TOOLS» =
      (".local/bin", ".local/lib", ".local/share/uv", ".local/share/pnpm", ".local/share/mise",
       ".pyenv", ".rbenv", ".nvm", ".volta", ".bun", ".deno", ".elan", ".ghcup", ".opam",
       ".juliaup", ".dotnet", ".cargo/bin", ".rustup", ".sdkman", ".asdf", "go/bin",
       ".nix-profile", "miniconda3", "anaconda3", "miniforge3", ".gitconfig", ".config/git") := rfl

/-- "Package caches under it shown with a throwaway layer on top" (DR-086.c14): the record's list
is the code's `HOME_CACHES`. -/
@[dr_claim "DR-086.c14"]
theorem caches_are_the_listed :
    Py.«logic».«common».«sandbox».«HOME_CACHES» =
      (".cache/uv", ".cache/pip", ".cache/pypoetry", ".cache/pre-commit", ".cache/yarn",
       ".cache/go-build", ".npm/_cacache", ".cargo/registry", ".cargo/git", "go/pkg/mod",
       ".m2/repository", ".gradle/caches") := rfl

/-- The bubblewrap flags `_command_flags` gives a foreground command (`die_with_parent`) and a
background one, with the network kept or cut off. -/
theorem command_flags (network dwp : Bool) :
    Py.«logic».«common».«sandbox».«_command_flags» network dwp =
      pure (["--unshare-pid", "--unshare-ipc", "--unshare-uts", "--unshare-cgroup-try"] ++
        (if dwp then ["--die-with-parent"] else []) ++ (if network then [] else ["--unshare-net"])) := by
  cases network <;> cases dwp <;> rfl

/-- "Each command gets its own PID, IPC and UTS namespaces, and dies with AutoSE" (DR-086.c15) -/
@[dr_claim "DR-086.c15"]
theorem own_namespaces_and_dies_with_autose (network : Bool) :
    ∃ fs, Py.«logic».«common».«sandbox».«_command_flags» network true = pure fs ∧
      "--unshare-pid" ∈ fs ∧ "--unshare-ipc" ∈ fs ∧ "--unshare-uts" ∈ fs ∧
      "--die-with-parent" ∈ fs := by
  refine ⟨_, command_flags network true, ?_⟩
  cases network <;> simp

/-- "A background command goes without `--die-with-parent`" (DR-086.c16) -/
@[dr_claim "DR-086.c16"]
theorem background_outlives (network : Bool) :
    ∃ fs, Py.«logic».«common».«sandbox».«_command_flags» network false = pure fs ∧
      "--die-with-parent" ∉ fs ∧ "--unshare-pid" ∈ fs := by
  refine ⟨_, command_flags network false, ?_⟩
  cases network <;> simp

/-- "The network is kept by default" (DR-086.c17): with the network on, no `--unshare-net`; with
it off, `--unshare-net`. -/
@[dr_claim "DR-086.c17"]
theorem network_kept_unless_cut (dwp : Bool) :
    (∃ fs, Py.«logic».«common».«sandbox».«_command_flags» true dwp = pure fs ∧
      "--unshare-net" ∉ fs) ∧
    (∃ fs, Py.«logic».«common».«sandbox».«_command_flags» false dwp = pure fs ∧
      "--unshare-net" ∈ fs) := by
  refine ⟨⟨_, command_flags true dwp, ?_⟩, ⟨_, command_flags false dwp, ?_⟩⟩ <;>
    cases dwp <;> simp

open Py.«logic».«common».«sandbox» in
/-- The extracted `mount_table` with `RUN_KEEP` and no pinned `.git` directory, spelled out. -/
theorem mount_table_spelled (root : String) (homes tools caches shown prot hid : List String) :
    mount_table root homes tools caches RUN_KEEP shown [] prot hid =
    pure ([⟨"ro", "/"⟩] ++ (homes.filter (· != "/")).map (fun h => ⟨"tmpfs", h⟩) ++
      tools.map (fun p => ⟨"ro", p⟩) ++ caches.map (fun p => ⟨"overlay", p⟩) ++
      [⟨"tmpfs", "/run"⟩, ⟨"ro", "/run/systemd/resolve"⟩, ⟨"tmpfs", "/tmp"⟩, ⟨"tmpfs", "/var/tmp"⟩,
       ⟨"dev", "/dev"⟩, ⟨"proc", "/proc"⟩] ++
      shown.map (fun p => ⟨"ro", p⟩) ++ [⟨"rw", root⟩] ++ prot.map (fun p => ⟨"ro", p⟩) ++
      hid.map (fun p => ⟨"hide", p⟩) : List Mount) := by
  -- The home directories: `/` dropped, the rest tmpfs mounts (a `mapM` of pure steps).
  have flat : ∀ hs : List String,
      (hs.map (fun home => if home = "/" then ([] : List Mount) else [⟨"tmpfs", home⟩])).flatten =
      (hs.filter (· != "/")).map (fun h => (⟨"tmpfs", h⟩ : Mount)) := by
    intro hs
    induction hs with
    | nil => rfl
    | cons x xs ih => by_cases hx : x = "/" <;> simp [hx, ih]
  have pureMap : ∀ hs : List String,
      hs.mapM (fun home => if home = "/" then (pure [] : Py.M (List Mount)) else pure [⟨"tmpfs", home⟩]) =
      pure (hs.map (fun home => if home = "/" then ([] : List Mount) else [⟨"tmpfs", home⟩])) :=
    Py.Effects.mapM_pure_fun _ _ (fun x => by by_cases hx : x = "/" <;> simp [hx])
  simp [mount_table, RUN_KEEP, RO, TMPFS, OVERLAY, DEV, PROC, RW, HIDE, pureMap, flat]

open Py.«logic».«common».«sandbox» in
/-- "`/run` replaced by an empty directory, with `/run/systemd/resolve` shown again read-only so
names resolve." (DR-086.c18): `RUN_KEEP` is that one path, and the table makes `/run` a tmpfs and
then shows it read-only on top. -/
@[dr_claim "DR-086.c18"]
theorem run_emptied_resolver_kept (root : String) (homes tools caches shown prot hid : List String) :
    RUN_KEEP = ["/run/systemd/resolve"] ∧
    ∃ pre post, mount_table root homes tools caches RUN_KEEP shown [] prot hid =
      pure (pre ++ [⟨"tmpfs", "/run"⟩, ⟨"ro", "/run/systemd/resolve"⟩] ++ post) := by
  refine ⟨rfl, ([⟨"ro", "/"⟩] ++ (homes.filter (· != "/")).map (fun h => ⟨"tmpfs", h⟩) ++
      tools.map (fun p => ⟨"ro", p⟩) ++ caches.map (fun p => ⟨"overlay", p⟩) : List Mount),
    [⟨"tmpfs", "/tmp"⟩, ⟨"tmpfs", "/var/tmp"⟩, ⟨"dev", "/dev"⟩, ⟨"proc", "/proc"⟩] ++ (shown.map (fun p => ⟨"ro", p⟩) ++ [⟨"rw", root⟩] ++ prot.map (fun p => ⟨"ro", p⟩) ++
      hid.map (fun p => ⟨"hide", p⟩) : List Mount), ?_⟩
  rw [mount_table_spelled]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

open Py.«logic».«common».«sandbox» in
/-- "An install reads what was downloaded before; what it adds is gone when the command ends."
(DR-086.c19): a cache is shown as itself with a throwaway overlay on top. -/
@[dr_claim "DR-086.c19"]
theorem cache_is_a_throwaway_overlay (p : String) :
    _flags [⟨OVERLAY, p⟩] = pure ["--overlay-src", p, "--tmp-overlay", p] := by
  simp [_flags, RO, RW, TMPFS, OVERLAY]

open Py.«logic».«common».«sandbox» in
/-- "A fresh `/tmp` and `/var/tmp`, a minimal `/dev`, and the sandbox's own `/proc`."
(DR-086.c20): the table has them, and they become bubblewrap's fresh tmpfs, `--dev` and
`--proc`. -/
@[dr_claim "DR-086.c20"]
theorem fresh_tmp_dev_proc (root : String) (homes tools caches shown prot hid : List String) :
    (∃ pre post, mount_table root homes tools caches RUN_KEEP shown [] prot hid =
      pure (pre ++ [⟨"tmpfs", "/tmp"⟩, ⟨"tmpfs", "/var/tmp"⟩, ⟨"dev", "/dev"⟩, ⟨"proc", "/proc"⟩] ++
        post)) ∧
    _flags [⟨TMPFS, "/tmp"⟩, ⟨TMPFS, "/var/tmp"⟩, ⟨DEV, "/dev"⟩, ⟨PROC, "/proc"⟩] =
      pure ["--tmpfs", "/tmp", "--tmpfs", "/var/tmp", "--dev", "/dev", "--proc", "/proc"] := by
  refine ⟨⟨([⟨"ro", "/"⟩] ++ (homes.filter (· != "/")).map (fun h => ⟨"tmpfs", h⟩) ++
      tools.map (fun p => ⟨"ro", p⟩) ++ caches.map (fun p => ⟨"overlay", p⟩) : List Mount) ++ [⟨"tmpfs", "/run"⟩, ⟨"ro", "/run/systemd/resolve"⟩], (shown.map (fun p => ⟨"ro", p⟩) ++ [⟨"rw", root⟩] ++ prot.map (fun p => ⟨"ro", p⟩) ++
      hid.map (fun p => ⟨"hide", p⟩) : List Mount), ?_⟩, ?_⟩
  · rw [mount_table_spelled]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  · simp [_flags, RO, RW, TMPFS, OVERLAY, DEV, PROC]

section
open Py Py.Effects

abbrev SMount := Py.«logic».«common».«sandbox».«Mount»

/-- `_under(path, base)`, as a value. -/
def underB (p b : String) : Bool :=
  if b == "/" then Py.Str.startswith p "/"
  else p == b || Py.Str.startswith p (Py.Str.rstripChars b "/" ++ "/")

theorem under_eq (p b : String) :
    Py.«logic».«common».«sandbox».«_under» p b = pure (underB p b) := by
  unfold Py.«logic».«common».«sandbox».«_under» underB
  by_cases h : b = "/"
  · subst h; simp
  · have : (b == "/") = false := by simpa using h
    simp [this]

/-- The extracted `resolve_mount`: the last entry at the path or above it. -/
theorem resolve_mount_last (table : List SMount) (p : String) :
    Triple (fun _ => True) (Py.«logic».«common».«sandbox».«resolve_mount» table p)
      (· = (table.filter fun m => underB p m.path).getLast?) (fun _ => True) := by
  unfold Py.«logic».«common».«sandbox».«resolve_mount»
  simp only [under_eq, pure_bind]
  refine triple_bind (triple_forIn_prefix _ table
    (fun done (s : Option SMount) => s = (done.filter fun m => underB p m.path).getLast?) ?_ _ rfl)
    fun s hs => triple_pure _ hs
  intro done m rest s _ hs
  by_cases hu : underB p m.path = true
  · simp only [hu, ite_true]
    exact triple_pure _ (by simp [hu])
  · simp only [hu, Bool.false_eq_true, ite_false]
    exact triple_pure _ (by simp [hu, hs])

/-- DR-086.c2 on the extracted `resolve_mount`: what a path is, is decided by the last entry at it
or above it; so an entry after the whole table decides every path at it or below it, whatever came
before. -/
@[dr_claim "DR-086.c2"]
theorem extracted_later_entry_decides (t : List SMount) (m : SMount) (p : String)
    (h : underB p m.path = true) :
    Triple (fun _ => True) (Py.«logic».«common».«sandbox».«resolve_mount» (t ++ [m]) p)
      (· = some m) (fun _ => True) :=
  triple_weaken (resolve_mount_last (t ++ [m]) p) (fun r hr => by simp [hr, h]) (fun _ h => h)

end

section
open Py Py.Effects

abbrev SMount' := Py.«logic».«common».«sandbox».«Mount»

/-- The bubblewrap flags one mount gives, by its kind (`hide` asks the file system which). -/
def Allowed (m : SMount') (s : List String) : Prop :=
  if m.kind = "ro" then s = ["--ro-bind", m.path, m.path]
  else if m.kind = "rw" then s = ["--bind", m.path, m.path]
  else if m.kind = "tmpfs" then s = ["--tmpfs", m.path]
  else if m.kind = "overlay" then s = ["--overlay-src", m.path, "--tmp-overlay", m.path]
  else if m.kind = "dev" then s = ["--dev", m.path]
  else if m.kind = "proc" then s = ["--proc", m.path]
  else if m.kind = "hide" then
    s = ["--tmpfs", m.path, "--remount-ro", m.path] ∨ s = ["--ro-bind", "/dev/null", m.path]
  else s = []

/-- Flags made of one allowed segment per mount, in the table's order. -/
def Segs (done : List SMount') (fl : List String) : Prop :=
  ∃ segs : List (SMount' × List String), segs.map Prod.fst = done ∧
    (∀ p ∈ segs, Allowed p.1 p.2) ∧ fl = (segs.map Prod.snd).flatten

theorem segs_snoc {done : List SMount'} {fl : List String} (m : SMount') (s : List String)
    (h : Segs done fl) (hs : Allowed m s) : Segs (done ++ [m]) (fl ++ s) := by
  obtain ⟨segs, h1, h2, h3⟩ := h
  refine ⟨segs ++ [(m, s)], by simp [h1], fun p hp => ?_, by simp [h3]⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact h2 p hp
  · simp at hp; subst hp; exact hs

/-- DR-086.c19 and c20 on the extracted `_flags`: whatever the file system answers, the bubblewrap
flags are one segment per mount, in order: an overlay is `--overlay-src p --tmp-overlay p` (an
install reads what was there; what it adds is gone when the command ends), a `tmpfs` mount (`/tmp`,
`/var/tmp`) is a fresh `--tmpfs`, `/dev` is `--dev`, `/proc` is `--proc`; only an `rw` mount
gives `--bind`. -/
@[dr_claim "DR-086.c19" "DR-086.c20"]
theorem flags_segments (table : List SMount') :
    Triple (fun _ => True) (Py.«logic».«common».«sandbox».«_flags» table) (Segs table)
      (fun _ => True) := by
  unfold Py.«logic».«common».«sandbox».«_flags»
  simp only [Py.eq_string, pure_bind]
  refine triple_bind (triple_forIn_prefix _ table Segs ?_ _ ⟨[], rfl, by simp, rfl⟩)
    fun fl h => triple_pure _ h
  intro done m rest fl _ hfl
  simp only [Py.«logic».«common».«sandbox».«RO», Py.«logic».«common».«sandbox».«RW»,
    Py.«logic».«common».«sandbox».«TMPFS», Py.«logic».«common».«sandbox».«OVERLAY»,
    Py.«logic».«common».«sandbox».«DEV», Py.«logic».«common».«sandbox».«PROC»,
    Py.«logic».«common».«sandbox».«HIDE», beq_iff_eq]
  by_cases h1 : m.kind = "ro"
  · simp only [h1, ite_true]; exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h1]))
  by_cases h2 : m.kind = "rw"
  · simp only [h2, ite_true]
    exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h2]))
  by_cases h3 : m.kind = "tmpfs"
  · simp only [h3]; exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h3]))
  by_cases h4 : m.kind = "overlay"
  · simp only [h4]; exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h4]))
  by_cases h5 : m.kind = "dev"
  · simp only [h5]; exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h5]))
  by_cases h6 : m.kind = "proc"
  · simp only [h6]; exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h6]))
  by_cases h7 : m.kind = "hide"
  · simp only [h7]
    refine triple_bind (Q := fun _ => True) ?_ fun d _ => ?_
    · refine triple_bind (triple_seq (triple_ext _ _ trivial) fun v => quiet_bool v _ _) fun b _ => ?_
      split
      · exact triple_seq (triple_seq (triple_ext _ _ trivial) fun v => quiet_bool v _ _) fun _ =>
          triple_pure _ trivial
      · exact triple_pure _ trivial
    split
    · exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h7]))
    · exact triple_pure _ (segs_snoc m _ hfl (by simp [Allowed, h7]))
  simp only [h1, h2, h3, h4, h5, h6, h7, ite_false]
  have := segs_snoc m [] hfl (by simp [Allowed, h1, h2, h3, h4, h5, h6, h7])
  simp only [List.append_nil] at this
  exact triple_pure _ this

end

end AutoSE.DR.DR_086
