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

/-- `_SHELL_KEYWORDS`: reserved words that run, test or loop over what follows them. -/
def shellKeywords : List String :=
  ["!", "coproc", "{", "}", "(", ")", "[[", "]]", "if", "then", "elif", "else", "fi", "while",
   "until", "for", "in", "do", "done", "case", "esac", "select", "function"]

/-- `_INLINE_PROGRAMS`: their first argument is a program in their own language. -/
def inlinePrograms : List String := ["sed", "gsed", "awk", "gawk", "mawk", "nawk"]

def destructive : List String :=
  ["rm", "rmdir", "dd", "shred", "mkfs", "chmod", "chown", "chgrp", "kill", "pkill", "killall",
   "shutdown", "reboot", "truncate", "curl", "wget",
   "mv", "cp", "tee", "ln", "install", "rsync", "unlink", "sponge", "patch", "tar", "zip", "unzip"]

/-- `_WRITING_OPTIONS`. -/
def writingOptions : String → List String
  | "git" => ["--output", "-O", "--open-files-in-pager", "--ext-diff"]
  | "sort" => ["-o", "--output"]
  | _ => []

/-- Whether `word` is `option`: a long option alone or with `=value`, a short one anywhere in a
cluster of short options. -/
def isOption (option word : String) : Bool :=
  match option.toList with
  | '-' :: '-' :: _ => word == option || (afterPrefixS (option ++ "=") word)
  | ['-', c] =>
    match word.toList with
    | '-' :: '-' :: _ => false
    | '-' :: cs => cs.contains c
    | _ => false
  | _ => false
where
  afterPrefixS (pre w : String) : Bool := pre.toList.isPrefixOf w.toList

/-- The words before a `--`. -/
def beforeDashes : Words → Words
  | [] => []
  | w :: ws => if w == "--" then [] else w :: beforeDashes ws

/-- `_writing_option(name, rest)` is not `None`. -/
def writes (name : String) (rest : Words) : Bool :=
  (beforeDashes rest).any (fun w => (writingOptions name).any (fun o => isOption o w))

/-- `_GROUPS`. -/
def groups : List (String × String) :=
  (["submodule", "remote", "worktree", "notes", "bisect", "lfs", "sparse-checkout", "reflog",
    "maintenance", "bundle", "replace", "hook", "range-diff"].map (("git", ·))) ++
  ((["docker", "podman"].flatMap fun t =>
    ["compose", "volume", "system", "image", "container", "network", "builder", "buildx",
     "context", "plugin", "secret", "config", "swarm", "node", "service", "stack", "manifest",
     "trust", "machine", "pod"].map ((t, ·)))) ++
  [("uv", "pip"), ("uv", "python"), ("uv", "cache"), ("uv", "self")] ++
  (["cache", "config", "owner", "dist-tag", "team", "access", "token", "org", "profile",
    "hook"].map (("npm", ·))) ++
  [("pnpm", "store"), ("yarn", "cache"), ("yarn", "config"), ("pip", "cache"), ("pip", "config"),
   ("pip3", "cache"), ("pip3", "config"), ("poetry", "env"), ("poetry", "cache"),
   ("poetry", "self"), ("poetry", "source"), ("poetry", "config"), ("conda", "env"),
   ("conda", "config"), ("mamba", "env"), ("kubectl", "config"), ("kubectl", "rollout"),
   ("helm", "repo"), ("helm", "plugin"), ("helm", "registry"), ("terraform", "state"),
   ("terraform", "workspace"), ("rustup", "toolchain"), ("rustup", "component"),
   ("rustup", "target"), ("rustup", "self"), ("rustup", "override"), ("brew", "services"),
   ("nix", "profile"), ("nix", "store")]

/-- `_DESTRUCTIVE_ACTIONS`. -/
def destructiveActions : List String :=
  ["delete", "remove", "rm", "rmi", "prune", "purge", "clean", "clear", "drop", "uninstall",
   "destroy", "kill", "stop", "down", "archive", "unarchive", "rename", "transfer", "sync", "set",
   "set-url", "set-head", "set-branches", "unset", "reset", "edit", "push", "publish", "deploy",
   "lock", "revoke", "logout", "foreach", "run", "exec", "up", "start", "restart", "create",
   "expire", "close", "merge", "comment", "cancel", "rerun", "disable", "enable", "fork", "clone",
   "import", "move", "mv", "use", "use-context", "set-context", "set-credentials", "undo",
   "rollback", "pull", "migrate", "copy", "cp", "replace"]

/-- `_GH_READ_ACTIONS`. -/
def ghReadActions : List String := ["view", "list", "ls", "status", "diff", "checks", "search"]

/-- `_group_pattern(program, name, sub, rest)`. -/
def groupPattern (program name sub : String) (rest : Words) : Option Pattern :=
  match rest.dropWhile (·.startsWith "-") with
  | [] => some (program :: sub :: rest)
  | verb :: _ =>
    if rest.head? != some verb then none
    else if verb ∈ destructiveActions || (name == "gh" && verb ∉ ghReadActions) then none
    else some [program, sub, verb]

/-- A group's pattern is a prefix of its words, like every other pattern. -/
theorem groupPattern_prefix (program name sub : String) (rest : Words) (q : Pattern)
    (h : groupPattern program name sub rest = some q) : q <+: program :: sub :: rest := by
  unfold groupPattern at h
  split at h
  · simp at h; subst h; exact List.prefix_refl _
  · rename_i verb tail _
    cases rest with
    | nil => simp at h
    | cons r rs =>
      simp only [List.head?_cons] at h
      by_cases hr : r = verb
      · subst hr; simp at h; obtain ⟨_, rfl⟩ := h
        exact ⟨rs, rfl⟩
      · simp [hr] at h

/-- `program in _SHELL_KEYWORDS or program.startswith(("(", "{"))`. -/
def shellSyntaxWord (program : String) : Bool :=
  program ∈ shellKeywords || program.startsWith "(" || program.startsWith "{"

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
   ("kubectl", "exec"), ("kubectl", "run"), ("gh", "api"), ("git", "config"),
   ("git", "difftool"), ("git", "mergetool"), ("gh", "extension"), ("gh", "alias")]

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

/-- The checks `_pattern_from` makes before it looks at what the program is: shell syntax, a
wrapper, a destructive or overwriting program, inline code, or an option that writes. -/
def refused (program : String) (rest : Words) : Bool :=
  shellSyntaxWord program || basename program ∈ wrappers || basename program ∈ destructive ||
    basename program ∈ inlinePrograms || writes (basename program) rest

/-- `name == "gh" or (name, sub) in _GROUPS`. -/
def isGroup (name sub : String) : Bool := name == "gh" || (name, sub) ∈ groups

/-- `_pattern_from(words)`: the leading words that name what runs, or `none` (once only).
Recursive like the Python (`python -m <tool> …` and runner subcommands re-enter it on the rest);
`fuel` is the word count, which bounds the recursion. -/
def patternFromAux : Nat → Words → Option Pattern
  | 0, _ => none
  | _, [] => none
  | fuel + 1, program :: rest =>
    let name := basename program
    if refused program rest then none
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
        else if isGroup name sub then groupPattern program name sub more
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

/-! ### Proved claims (GHSA-6r79-m84v-487c) -/

/-- Every name a check before the interpreter branch refuses is something else too. -/
theorem subcommands_plain :
    subcommands.all (fun n => !interpreter n && n ∉ wrappers && n ∉ destructive &&
      n ∉ inlinePrograms) = true := by decide +kernel

private theorem unfold_cons (p : String) (rest : Words) :
    patternFrom (p :: rest) = patternFromAux (rest.length + 1) (p :: rest) := rfl

/-- DR-048.c4, the shell's syntax and wrappers: a reserved word or a subshell or group opener
(`! …`, `coproc …`, `(…`, `{…`), a wrapper, or a program whose first argument is inline code
(`sed`, `awk`) is never offered, whatever follows it. With DR-048.c3 (`no_offer_no_match`),
nothing covers it either. -/
@[dr_claim "DR-048.c4" "DR-048.c11" "DR-048.c12"]
theorem syntax_wrappers_and_inline_code_never_offered (p : String) (rest : Words)
    (h : shellSyntaxWord p = true ∨ basename p ∈ wrappers ∨ basename p ∈ inlinePrograms) :
    patternFrom (p :: rest) = none := by
  have hr : refused p rest = true := by rcases h with h | h | h <;> simp [refused, h]
  rw [unfold_cons]; simp only [patternFromAux]; simp [hr]

/-- DR-048.c5 and c15, programs: a command that deletes, overwrites, changes permissions, stops
processes or reaches the network (`rm`, `mv`, `cp`, `tee`, `chmod`, `kill`, `curl`, …), or one
given an option that writes a file or runs a program (`git diff --output=…`, `sort -o`), is
never offered. -/
@[dr_claim "DR-048.c15"]
theorem destructive_never_offered (p : String) (rest : Words)
    (h : basename p ∈ destructive ∨ writes (basename p) rest = true) :
    patternFrom (p :: rest) = none := by
  have hr : refused p rest = true := by rcases h with h | h <;> simp [refused, h]
  rw [unfold_cons]; simp only [patternFromAux]; simp [hr]

/-- No `gh` pair, and no group, is a runner or a project runner. -/
theorem groups_not_runners :
    groups.all (fun g => g ∉ runners && g ∉ projectRunners) = true := by decide +kernel

private theorem group_not_runner (name sub : String)
    (hg : name = "gh" ∨ (name, sub) ∈ groups) :
    (name, sub) ∉ runners ∧ (name, sub) ∉ projectRunners := by
  rcases hg with hg | hg
  · subst hg; simp [runners, projectRunners]
  · have := List.all_eq_true.mp groups_not_runners _ hg
    simpa using this

/-- A destructive action, or a `gh` action that does not only read, gets no pattern. -/
theorem groupPattern_none (p name sub verb : String) (more : Words)
    (hv0 : verb.startsWith "-" = false)
    (hv : verb ∈ destructiveActions ∨ (name = "gh" ∧ verb ∉ ghReadActions)) :
    groupPattern p name sub (verb :: more) = none := by
  rcases hv with hv | ⟨hgh, hv⟩ <;> simp [groupPattern, List.dropWhile, *]

/-- DR-048.c5, subcommands: a destructive subcommand (`git push`, `git reset`, `npm publish`,
…) is never offered, and in a group of actions (`gh repo`, `git submodule`, `docker compose`)
neither is a destructive action (`gh repo delete`, `git submodule foreach`), nor any `gh`
action that is not one of the few that only read. -/
@[dr_claim "DR-048.c5" "DR-048.c14"]
theorem destructive_subcommands_never_offered (p sub verb : String) (more : Words)
    (hs : basename p ∈ subcommands) :
    ((basename p, sub) ∈ destructiveSub → patternFrom (p :: sub :: more) = none) ∧
    ((basename p = "gh" ∨ (basename p, sub) ∈ groups) → verb.startsWith "-" = false →
      (verb ∈ destructiveActions ∨ (basename p = "gh" ∧ verb ∉ ghReadActions)) →
      patternFrom (p :: sub :: verb :: more) = none) := by
  have hall := List.all_eq_true.mp subcommands_plain _ hs
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hall
  obtain ⟨⟨⟨hi, hwr⟩, hd⟩, hin⟩ := hall
  constructor
  · intro hds
    by_cases hk : shellSyntaxWord p = true
    · exact syntax_wrappers_and_inline_code_never_offered _ _ (.inl hk)
    by_cases hw : writes (basename p) (sub :: more) = true
    · exact destructive_never_offered _ _ (.inr hw)
    have hr : refused p (sub :: more) = false := by
      simp only [Bool.not_eq_true] at hk hw; simp [refused, hk, hwr, hd, hin, hw]
    rw [unfold_cons]; simp only [patternFromAux]
    simp [hr, hi, hs, hds]
  · intro hg hv0 hv
    by_cases hk : shellSyntaxWord p = true
    · exact syntax_wrappers_and_inline_code_never_offered _ _ (.inl hk)
    by_cases hw : writes (basename p) (sub :: verb :: more) = true
    · exact destructive_never_offered _ _ (.inr hw)
    have hr : refused p (sub :: verb :: more) = false := by
      simp only [Bool.not_eq_true] at hk hw; simp [refused, hk, hwr, hd, hin, hw]
    have hnr := group_not_runner _ _ hg
    have hig : isGroup (basename p) sub = true := by
      rcases hg with hg | hg <;> simp [isGroup, hg]
    rw [unfold_cons]; simp only [patternFromAux]
    simp [hr, hi, hs, hnr.1, hnr.2, hig, groupPattern_none p _ sub verb more hv0 hv]

/-- DR-048.c3 for groups: a group command's pattern names its action, so allowing
`gh repo view` (pattern `gh repo view`) does not cover `gh repo delete`, nor
`git submodule status` `git submodule foreach`. -/
@[dr_claim "DR-048.c13"]
theorem group_pattern_names_the_action (p sub verb : String) (more : Words) (q : Pattern)
    (hv : verb.startsWith "-" = false)
    (h : groupPattern p (basename p) sub (verb :: more) = some q) : q = [p, sub, verb] := by
  simp only [groupPattern, List.dropWhile, hv] at h
  simp at h
  exact h.2.symm

/-- DR-048.c14, options: in a group, an option before the action makes it only once, since
the option may take the next word as its value (`gh repo -R owner/x delete`). -/
@[dr_claim "DR-048.c14"]
theorem group_options_before_action (p name sub opt verb : String) (more : Words)
    (ho : opt.startsWith "-" = true) (hv : verb.startsWith "-" = false) (opts : Words)
    (hos : opts.all (·.startsWith "-") = true) :
    groupPattern p name sub (opt :: opts ++ verb :: more) = none := by
  have hd : (opt :: opts ++ verb :: more).dropWhile (·.startsWith "-") = verb :: more := by
    simp only [List.cons_append, List.dropWhile_cons, ho, if_true]
    induction opts with
    | nil => simp [List.dropWhile_cons, hv]
    | cons o os ih =>
      simp only [List.all_cons, Bool.and_eq_true] at hos
      simp [List.dropWhile_cons, hos.1, ih hos.2]
  have : opt ≠ verb := by intro h; subst h; simp_all
  unfold groupPattern; rw [hd]; simp [this]

/-- The advisory's commands, now: none is offered, and nothing covers them. -/
example :
    patternFrom ["!", "true"] = none ∧ patternFrom ["coproc", "true"] = none ∧
    patternFrom ["gh", "repo", "view"] = some ["gh", "repo", "view"] ∧
    covered [["gh", "repo", "view"]] [["gh", "repo", "delete", "x", "--yes"]] = false ∧
    covered [["git", "submodule", "status"]] [["git", "submodule", "foreach", "rm", "-rf", "."]] = false ∧
    patternFrom ["mv", "a", "b"] = none ∧ patternFrom ["sed", "-i", "s/a/b/", "src/main.py"] = none ∧
    patternFrom ["git", "diff", "--output=src/main.py"] = none ∧
    patternFrom ["git", "diff", "--stat"] = some ["git", "diff"] ∧
    patternFrom ["git", "remote", "-v"] = some ["git", "remote", "-v"] := by decide +kernel

/-! ### Before the fix (GHSA-6r79-m84v-487c)

`_pattern_from` as it was: no shell keywords, no groups, no overwriting commands, `sed` and
`awk` offered, no writing options. Kept to show what the advisory found. -/

def destructiveBefore : List String :=
  ["rm", "rmdir", "dd", "shred", "mkfs", "chmod", "chown", "chgrp", "kill", "pkill", "killall",
   "shutdown", "reboot", "truncate", "curl", "wget"]

def arbitraryBefore : List (String × String) :=
  [("docker", "run"), ("docker", "exec"), ("podman", "run"), ("podman", "exec"),
   ("kubectl", "exec"), ("kubectl", "run"), ("gh", "api"), ("git", "config")]

def patternFromAuxBefore : Nat → Words → Option Pattern
  | 0, _ => none
  | _, [] => none
  | fuel + 1, program :: rest =>
    let name := basename program
    if name ∈ wrappers then none
    else if name ∈ destructiveBefore then none
    else if interpreter name then
      match rest with
      | [] => none
      | "-m" :: m :: tail =>
        if m.startsWith "-" then none
        else if m ∈ subcommands then
          (patternFromAuxBefore fuel (m :: tail)).map (fun inner => program :: "-m" :: inner)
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
        else if (name, sub) ∈ arbitraryBefore then none
        else if (name, sub) ∈ destructiveSub then none
        else if (name, sub) ∈ projectRunners then some [program, sub]
        else if (name, sub) ∈ runners then
          match more with
          | [] => some [program, sub]
          | m :: _ =>
            if m.startsWith "-" then none
            else (patternFromAuxBefore fuel more).map (fun inner => program :: sub :: inner)
        else some [program, sub]
    else some [program]

def patternFromBefore (ws : Words) : Option Pattern := patternFromAuxBefore ws.length ws

def coveredBefore (allowed : List Pattern) (parts : List Words) : Bool :=
  match (parts.filter (fun p => !neutral p)).mapM patternFromBefore with
  | none => false
  | some [] => [["cd"]].all (· ∈ allowed)
  | some ps => ps.eraseDups.all (· ∈ allowed)

/-- Shell reserved words that run the command after them, missing from `_WRAPPERS`:
allowing `! true` once covered `! rm -rf .`. The real program, `rm`, was never examined. -/
theorem bang_prefix_covers_rm_before :
    patternFromBefore ["!", "true"] = some ["!"] ∧
    coveredBefore [["!"]] [["!", "rm", "-rf", "."]] = true ∧
    patternFromBefore ["rm", "-rf", "."] = none := by decide +kernel

/-- `coproc` likewise. -/
theorem coproc_covers_anything_before :
    coveredBefore [["coproc"]] [["coproc", "rm", "-rf", "src"]] = true := by decide +kernel

/-- The pattern stopped at the subcommand, so allowing `gh repo view` covered
`gh repo delete x --yes`, and allowing `git submodule status` covered
`git submodule foreach rm -rf .`. -/
theorem sibling_subcommands_covered_before :
    patternFromBefore ["gh", "repo", "view"] = some ["gh", "repo"] ∧
    coveredBefore [["gh", "repo"]] [["gh", "repo", "delete", "x", "--yes"]] = true ∧
    coveredBefore [["git", "submodule"]] [["git", "submodule", "foreach", "rm", "-rf", "."]] = true := by
  decide +kernel

/-- Commands that overwrite files were offered: `mv`, and an allowance for `sed` covered
`sed -i`, one for `git diff` covered `git diff --output=…`. -/
theorem overwriting_commands_offered_before :
    patternFromBefore ["mv", "a", "b"] = some ["mv"] ∧
    coveredBefore [["sed"]] [["sed", "-i", "s/a/b/", "src/main.py"]] = true ∧
    coveredBefore [["git", "diff"]] [["git", "diff", "--output=src/main.py"]] = true := by
  decide +kernel

end AutoSE.Allowance
