/-
Standing allowances for `run_command` (DR-048, DR-052): `_pattern_from`, `_chain_patterns`
and `standing_for` in `src/logic/common/allowances.py`.

The model starts after `shlex.split`: a command part is its list of words, and a chain is a
list of parts. Shell-syntax rejection (`_SHELL_SYNTAX`) and output shaping are not modelled;
they act before the words exist. The tables are copied in full from the Python.

`interpreter` stands for the `_INTERPRETERS` regex; it is given as the explicit list of names
the regex accepts without a version suffix, plus `python*`/`pypy*` handled by prefix.
-/
import AutoSEModel.Trace

namespace AutoSE.Allowance

abbrev Words := List String
abbrev Pattern := List String

def wrappers : List String :=
  ["sudo", "doas", "su", "env", "xargs", "nohup", "timeout", "watch", "nice", "ionice", "time",
   "exec", "eval", "command", "builtin", "source", ".", "sh", "bash", "zsh", "dash", "fish",
   "ksh", "ssh", "parallel", "script", "busybox", "chroot", "unshare", "flock", "stdbuf",
   "setsid", "strace"]

def destructive : List String :=
  ["rm", "rmdir", "dd", "shred", "mkfs", "chmod", "chown", "chgrp", "kill", "pkill", "killall",
   "shutdown", "reboot", "truncate", "curl", "wget"]

def subcommands : List String :=
  ["git", "npm", "pnpm", "yarn", "uv", "cargo", "go", "pip", "pip3", "poetry", "pipenv", "hatch",
   "pdm", "conda", "mamba", "make", "just", "gh", "docker", "podman", "kubectl", "helm",
   "terraform", "mvn", "gradle", "rustup", "brew", "apt", "apt-get", "dnf", "pacman",
   "systemctl", "journalctl", "nix", "mix", "bundle", "rake", "composer", "swift", "zig", "tox",
   "nox", "ruff", "mypy"]

def runners : List (String × String) :=
  [("uv", "run"), ("uv", "tool"), ("npm", "run"), ("npm", "exec"), ("pnpm", "run"),
   ("pnpm", "exec"), ("pnpm", "dlx"), ("yarn", "run"), ("yarn", "exec"), ("yarn", "dlx"),
   ("poetry", "run"), ("pipenv", "run"), ("hatch", "run"), ("pdm", "run"), ("conda", "run"),
   ("mamba", "run"), ("nix", "run"), ("nix", "shell"), ("bundle", "exec")]

def projectRunners : List (String × String) :=
  [("go", "run"), ("cargo", "run"), ("cargo", "test"), ("go", "test")]

def arbitrary : List (String × String) :=
  [("docker", "run"), ("docker", "exec"), ("podman", "run"), ("podman", "exec"),
   ("kubectl", "exec"), ("kubectl", "run"), ("gh", "api"), ("git", "config")]

def destructiveSub : List (String × String) :=
  [("git", "push"), ("git", "reset"), ("git", "clean"), ("git", "rebase"), ("git", "checkout"),
   ("git", "restore"), ("git", "rm"), ("git", "branch"), ("git", "tag"), ("git", "stash"),
   ("git", "filter-branch"), ("npm", "publish"), ("pnpm", "publish"), ("yarn", "publish"),
   ("cargo", "publish"), ("uv", "publish"), ("poetry", "publish"), ("gh", "release"),
   ("gh", "pr"), ("docker", "push"), ("docker", "rm"), ("docker", "rmi"), ("kubectl", "delete"),
   ("terraform", "apply"), ("terraform", "destroy"), ("pip", "uninstall"),
   ("pip3", "uninstall"), ("systemctl", "stop"), ("systemctl", "disable")]

def infoFlags : List String := ["--version", "-V", "-VV", "--help", "-h"]

/-- `rest` after `pre` when `pre` is a prefix of `cs`, over characters so the kernel reduces it. -/
def afterPrefix : List Char → List Char → Option (List Char)
  | [], rest => some rest
  | _ :: _, [] => none
  | p :: ps, c :: cs => if p == c then afterPrefix ps cs else none

/-- `python[0-9.]*` / `pypy[0-9.]*`: the prefix, then only digits and dots. -/
def versionedName (pre : String) (name : String) : Bool :=
  match afterPrefix pre.toList name.toList with
  | some rest => rest.all (fun c => c.isDigit || c == '.')
  | none => false

def interpreter (name : String) : Bool :=
  name ∈ ["node", "nodejs", "deno", "bun", "ruby", "perl", "php", "lua", "Rscript", "npx",
          "bunx", "uvx", "pipx", "java", "dotnet"] ||
  versionedName "python" name || versionedName "pypy" name

/-- The kernel can now evaluate `python` witnesses. -/
example : interpreter "python3.12" = true ∧ interpreter "pythonx" = false ∧
    interpreter "pypy" = true := by decide +kernel

/-- `program.rsplit("/", 1)[-1]`. -/
def basename (p : String) : String :=
  String.ofList ((p.toList.reverse.takeWhile (· != '/')).reverse)

/-- `_pattern_from(words)`: the leading words that name what runs, or `none` (once only).
Recursive like the Python (`python -m <tool> …` and runner subcommands re-enter it on the rest);
`fuel` is the word count, which bounds the recursion. -/
def patternFromAux : Nat → Words → Option Pattern
  | 0, _ => none
  | _, [] => none
  | fuel + 1, program :: rest =>
    let name := basename program
    if name ∈ wrappers then none
    else if name ∈ destructive then none
    else if interpreter name then
      match rest with
      | [] => none
      | "-m" :: m :: tail =>
        if m.startsWith "-" then
          -- `rest[0] == "-m"` but `rest[1]` is a flag: falls to the flag rule below.
          none
        else if m ∈ subcommands then
          (patternFromAux fuel (m :: tail)).map (fun inner => program :: "-m" :: inner)
        else some [program, "-m", m]
      | r :: _ =>
        if r ∈ infoFlags then some [program, r]
        else if r.startsWith "-" then none
        else some [program, r]
    else if name ∈ subcommands then
      match rest with
      | [] => some [program]
      | sub :: more =>
        if sub.startsWith "-" then none
        else if (name, sub) ∈ arbitrary then none
        else if (name, sub) ∈ destructiveSub then none
        else if (name, sub) ∈ projectRunners then some [program, sub]
        else if (name, sub) ∈ runners then
          match more with
          | [] => some [program, sub]
          | m :: _ =>
            if m.startsWith "-" then none
            else (patternFromAux fuel more).map (fun inner => program :: sub :: inner)
        else some [program, sub]
    else some [program]

@[py_mirror "logic.common.allowances._pattern_from"]
def patternFrom (ws : Words) : Option Pattern := patternFromAux ws.length ws

/-- `cd` with at most one argument decides nothing on its own (DR-052). -/
def neutral (ws : Words) : Bool := ws.head? == some "cd" && ws.length ≤ 2

/-- `_chain_patterns` over already-split parts. -/
@[py_mirror "logic.common.allowances._chain_patterns"]
def chainPatterns (parts : List Words) : Option (List Pattern) :=
  let relevant := parts.filter (fun p => !neutral p)
  match relevant.mapM patternFrom with
  | none => none
  | some [] => some [["cd"]]
  | some ps => some ps.eraseDups

/-- `standing_for`: covered iff every part's pattern is already allowed. -/
@[py_mirror "logic.common.allowances.standing_for"]
def covered (allowed : List Pattern) (parts : List Words) : Bool :=
  match chainPatterns parts with
  | none => false
  | some ps => ps.all (· ∈ allowed)

/-! ### Proved claims -/

/-- DR-048: "every rule that refused to offer a standing yes also refuses to match one". -/
@[dr_claim "DR-048.c3"]
theorem no_offer_no_match (allowed : List Pattern) (parts : List Words)
    (h : chainPatterns parts = none) : covered allowed parts = false := by
  simp [covered, h]

/-- DR-052: a chain is covered only when every part is (each part's pattern is allowed). -/
@[dr_claim "DR-052.c4"]
theorem covered_needs_every_part (allowed : List Pattern) (parts : List Words) (ps : List Pattern)
    (h : chainPatterns parts = some ps) (hc : covered allowed parts = true) :
    ∀ p ∈ ps, p ∈ allowed := by
  simp [covered, h] at hc; exact hc

/-- A wrapper or destructive program on its own is never offered. -/
theorem destructive_never_offered (p : String) (rest : Words) (h : basename p ∈ destructive) :
    patternFrom (p :: rest) = none := by
  have hw : basename p ∉ wrappers := by
    intro hw; simp [destructive, wrappers] at h hw; rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> simp [h] at hw
  simp [patternFrom, patternFromAux, hw, h]

/-! ### Refuted claims -/

/-- Shell reserved words that run the command after them, missing from `_WRAPPERS`:
allowing `! true` once covers `! rm -rf .`. The real program, `rm`, is never examined. -/
@[dr_refutes "DR-048.c4" "GHSA-6r79-m84v-487c"]
theorem bang_prefix_covers_rm :
    patternFrom ["!", "true"] = some ["!"] ∧ covered [["!"]] [["!", "rm", "-rf", "."]] = true ∧
    patternFrom ["rm", "-rf", "."] = none := by decide +kernel

/-- `coproc` likewise. -/
theorem coproc_covers_anything : covered [["coproc"]] [["coproc", "rm", "-rf", "src"]] = true := by
  decide +kernel

/-- DR-048: a standing yes "covers calls like this one". The pattern stops at the
subcommand, so allowing `gh repo view` covers `gh repo delete x --yes`, and allowing
`git submodule status` covers `git submodule foreach rm -rf .` (which runs a command). -/
@[dr_refutes "DR-048.c5" "GHSA-6r79-m84v-487c"]
theorem sibling_subcommands_covered :
    patternFrom ["gh", "repo", "view"] = some ["gh", "repo"] ∧
    covered [["gh", "repo"]] [["gh", "repo", "delete", "x", "--yes"]] = true ∧
    covered [["git", "submodule"]] [["git", "submodule", "foreach", "rm", "-rf", "."]] = true := by
  decide +kernel

/-- Commands that overwrite files are not in `_DESTRUCTIVE`: `mv`, `tee`, `cp` get a standing
yes, and an allowance for `sed` covers `sed -i`. -/
theorem overwriting_commands_offered :
    patternFrom ["mv", "a", "b"] = some ["mv"] ∧
    covered [["sed"]] [["sed", "-i", "s/a/b/", "src/main.py"]] = true ∧
    covered [["git", "diff"]] [["git", "diff", "--output=src/main.py"]] = true := by decide +kernel

end AutoSE.Allowance
