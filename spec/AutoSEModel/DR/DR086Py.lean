/-
DR-086 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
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

end AutoSE.DR.DR_086
