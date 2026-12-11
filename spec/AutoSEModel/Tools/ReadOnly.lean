/-
The read-only shell of Plan and Design (#59, DR-008, DR-085): `read_only_refusal`,
`_read_only_segments` and `_segment_refusal` in `src/logic/common/tools/shell.py`, and the
gate `_reading_shell` puts in front of `run_command` in `src/logic/workflows/stages.py`.

The lexer is a left-to-right machine over the command's characters, as the Python loop is: it
honours quotes, splits simple commands at `|`, `||`, `&&` and `;`, and refuses at the first
character the shell would give another meaning outside quotes. A Python `str` is a `List Char`
here. `tests/model/test_differential_read_only.py` checks the mirror against the Python.

What the model cannot say is that the allowed programs, with the options left to them, do not
write: that is a fact about `ls`, `grep`, `git log`, … , not about AutoSE's code.
`tests/test_read_only_commands.py` checks it by running what the gate allows and comparing every
byte of the workspace, `.git` included, before and after.
-/
import AutoSEModel.Tools.Slips
import AutoSEModel.Tools.Stages
import AutoSEModel.Tools.Env

namespace AutoSE.Tools.ReadOnly

abbrev Str := List Char

/-- `READ_ONLY_PROGRAMS`. -/
def programs : List String :=
  ["ls", "cat", "head", "tail", "wc", "grep", "find", "git", "python", "python3",
   "pwd", "tree", "file", "stat"]

/-- `READ_ONLY_GIT`. -/
def gitSubcommands : List String := ["log", "show", "ls-files", "grep"]

/-- `_FIND_WRITES`. -/
def findWrites : List String :=
  ["-exec", "-execdir", "-ok", "-okdir", "-delete", "-fprint", "-fprint0", "-fprintf", "-fls",
   "-files0-from"]

/-- `_OPTIONS_THAT_WRITE`. -/
def optionsThatWrite : String → List String
  | "git" => ["--output", "--ext-diff", "--open-files-in-pager", "--exec", "--show-signature",
              "--format", "--pretty", "--oneline", "--help", "--remerge-diff", "--diff-merges",
              "--dd", "--file", "--exclude-from"]
  | "tree" => ["--output", "--fromfile", "--gitfile"]
  | "file" => ["--compile", "--uncompress", "--preserve-date", "--files-from"]
  | "grep" => ["--file", "--exclude-from"]
  | "wc" => ["--files0-from"]
  | _ => []

/-- `_SHORT_OPTIONS_THAT_WRITE`. -/
def shortThatWrite : String → List Char
  | "tree" => ['o', 'R']
  | "file" => ['C', 'z', 'Z', 'p', 'f']
  | "git" => ['O', 'f', 'X']
  | "grep" => ['f']
  | _ => []

/-- `_UNQUOTED_REFUSED`: the reason for a character refused outside quotes. -/
def unquotedRefused (c : Char) : Option String :=
  if c == '>' || c == '<' then some "a redirection"
  else if c == '`' || c == '$' then some "a substitution"
  else if c == '*' || c == '?' || c == '[' || c == ']' then some "a wildcard"
  else if c == '{' || c == '}' then some "braces"
  else if c == '(' || c == ')' then some "a subshell"
  else if c == '\\' then some "a backslash"
  else if c == '~' then some "a home path"
  else if c == '#' then some "a comment"
  else if c == '!' then some "a history mark"
  else if c == '\n' || c == '\r' then some "more than one line"
  else none

inductive Mode where
  | normal | single | double
  /-- Just after a `|`: a second `|` belongs to it. -/
  | afterPipe
  /-- Just after an `&`: only a second `&` may follow. -/
  | afterAmp
  deriving DecidableEq, Repr

structure Lex where
  segments : List (List String) := [[]]
  word : Option Str := none
  mode : Mode := .normal
  deriving Repr

def Lex.endWord (s : Lex) : Lex :=
  match s.word with
  | none => s
  | some w =>
    { s with segments := s.segments.dropLast ++ [s.segments.getLastD [] ++ [String.ofList w]],
             word := none }

def Lex.push (s : Lex) (c : Char) : Lex := { s with word := some ((s.word.getD []) ++ [c]) }

def Lex.newSegment (s : Lex) : Lex := { s with segments := s.segments ++ [[]] }

/-- One character outside quotes. -/
def normalStep (s : Lex) (c : Char) : Except String Lex :=
  if c == '\'' then .ok { s with word := some (s.word.getD []), mode := .single }
  else if c == '"' then .ok { s with word := some (s.word.getD []), mode := .double }
  else if c == ' ' || c == '\t' then .ok s.endWord
  else if c == '|' then .ok { s.endWord.newSegment with mode := .afterPipe }
  else if c == ';' then .ok s.endWord.newSegment
  else if c == '&' then .ok { s.endWord with mode := .afterAmp }
  else match unquotedRefused c with
    | some why => .error why
    | none => .ok (s.push c)

/-- One step of `_read_only_segments`' loop. -/
def step (s : Lex) (c : Char) : Except String Lex :=
  match s.mode with
  | .single => if c == '\'' then .ok { s with mode := .normal } else .ok (s.push c)
  | .double =>
    if c == '"' then .ok { s with mode := .normal }
    else if c == '$' || c == '`' || c == '\\' then
      .error "a substitution or backslash inside double quotes"
    else .ok (s.push c)
  | .afterAmp =>
    if c == '&' then .ok { s.newSegment with mode := .normal }
    else .error "running in the background (&)"
  | .afterPipe =>
    if c == '|' then .ok { s with mode := .normal } else normalStep { s with mode := .normal } c
  | .normal => normalStep s c

/-- `_read_only_segments`: the simple commands as words, or why the command is refused. -/
@[py_mirror "logic.common.tools.shell._read_only_segments"]
def segments (cmd : Str) : Except String (List (List String)) := do
  let s ← cmd.foldlM step {}
  match s.mode with
  | .single | .double => throw "an unclosed quote"
  | .afterAmp => throw "running in the background (&)"
  | _ =>
    let segs := s.endWord.segments
    if segs.any (·.isEmpty) then throw "an empty command" else return segs

def startsWith (s p : String) : Bool := p.toList.isPrefixOf s.toList

/-- Python's `p in s`. -/
def has (s p : String) : Bool :=
  let sl := s.toList; let pl := p.toList
  (List.range (sl.length + 1)).any fun i => pl.isPrefixOf (sl.drop i)

/-- The option's name: what comes before a `=`. -/
def optionName (arg : String) : String := String.ofList (arg.toList.takeWhile (· != '='))

/-- One argument's refusal under `_OPTIONS_THAT_WRITE` and `_SHORT_OPTIONS_THAT_WRITE`. -/
def argWrites (name arg : String) : Bool :=
  let option := optionName arg
  (optionsThatWrite name).any (fun bad =>
    startsWith arg bad || (option.length > 2 && startsWith bad option)) ||
  (name == "git" && has arg "%") ||
  (let letters := shortThatWrite name
   !letters.isEmpty && startsWith arg "-" && !startsWith arg "--" &&
     (arg.toList.drop 1).any (· ∈ letters))

/-- `git`'s refusal message when its first argument is not a read-only subcommand. -/
def gitMessage : List String → String
  | sub :: _ => if sub == "" then "git is not on the read-only list"
                else "git " ++ sub ++ " is not on the read-only list"
  | [] => "git is not on the read-only list"

/-- `_segment_refusal`. -/
@[py_mirror "logic.common.tools.shell._segment_refusal"]
def segmentRefusal : List String → Option String
  | [] => some "an empty command"
  | name :: args =>
    if name ∉ programs then some (name ++ " is not on the read-only list")
    else if name == "python" || name == "python3" then
      if args == ["--version"] || args == ["-V"] then none
      else some (name ++ " may run only as --version")
    else if name == "git" && !(args.head?.any (· ∈ gitSubcommands)) then some (gitMessage args)
    else if name == "find" && args.any (· ∈ findWrites) then
      some ("find " ++ (args.find? (· ∈ findWrites)).getD "")
    else (args.find? (argWrites name)).map (fun a => name ++ " " ++ a)

/-- `read_only_refusal`: the first reason, or none when every simple command may run. -/
@[py_mirror "logic.common.tools.shell.read_only_refusal"]
def refusal (cmd : Str) : Option String :=
  match segments cmd with
  | .error why => some why
  | .ok segs => segs.findSome? segmentRefusal

/-- `_reading_shell`'s decision: does the command reach `run_command`? `changes_files` is asked
first only to word the refusal: every command it flags (a redirection, a program that writes, a
git subcommand that does) is also refused by `read_only_refusal`, which a property test in
`tests/test_read_only_commands.py` checks, so the gate runs exactly what `read_only_refusal`
lets through. Where the shell is not POSIX sh (`os.name == "nt"`, cmd.exe), it runs nothing:
cmd.exe quotes differently, so the reading check only runs on POSIX shells. -/
@[py_mirror "logic.workflows.stages._reading_shell" "logic.workflows.stages._posix_shell"]
def runs (posix : Bool) (cmd : Str) : Bool := posix && (refusal cmd).isNone

/-- `_reading_shell`'s refusal where the shell is not POSIX sh. -/
def notPosixMessage (stage after : String) : String :=
  "Refused: " ++ stage ++ " cannot run commands on Windows: cmd.exe quotes differently, " ++
    "so the reading check only runs on POSIX shells. " ++ after

/-- `READ_ONLY_HINT`. -/
def hint : String :=
  "It may run ls, cat, head, tail, wc, grep, find, pwd, tree, file, stat, " ++
  "git log/show/ls-files/grep and python --version, joined with |, ||, && or ;, " ++
  "with no redirection, wildcard or $. For git status and git diff, use the git_status and git_diff tools."

/-- What `_reading_shell` tells the model after the stage's name. -/
def whereText (stage : String) : String :=
  if stage == "Design" then
    "Your design note is your reply: write it there and the next stage gets it."
  else "Read and decide here; put the change in the plan and the next stage will make it."

/-- `_reading_shell`'s refusal of a command `read_only_refusal` refuses. -/
def message (stage why : String) : String :=
  "Refused: " ++ stage ++ " runs only commands that read (" ++ why ++ "). " ++ hint ++ " " ++
    whereText stage

/-! ## What the gate lets through -/

theorem findSome_none {α β} (f : α → Option β) :
    ∀ (l : List α), l.findSome? f = none → ∀ x ∈ l, f x = none := by
  intro l; induction l with
  | nil => intro _ x hx; cases hx
  | cons a l ih =>
    intro h x hx
    simp only [List.findSome?] at h
    split at h
    · cases h
    · rename_i hfa
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hfa
      · exact ih h x hx

/-- A command `read_only_refusal` lets through splits into simple commands, each of which
`_segment_refusal` accepts. -/
theorem allowed_segments (cmd : Str) (h : refusal cmd = none) :
    ∃ segs, segments cmd = .ok segs ∧ ∀ seg ∈ segs, segmentRefusal seg = none := by
  unfold refusal at h
  cases hs : segments cmd with
  | error why => rw [hs] at h; cases h
  | ok segs => rw [hs] at h; exact ⟨segs, rfl, findSome_none _ segs h⟩

/-- What `_segment_refusal` accepts: an allowlisted program; `python` only for its version;
`git` only with a read-only subcommand first; `find` with no action that writes or runs; and no
argument that is, or abbreviates, an option that makes the program write or run another. -/
theorem accepted_segment (name : String) (args : List String)
    (h : segmentRefusal (name :: args) = none) :
    name ∈ programs ∧
    ((name = "python" ∨ name = "python3") → args = ["--version"] ∨ args = ["-V"]) ∧
    (name = "git" → ∃ sub, args.head? = some sub ∧ sub ∈ gitSubcommands) ∧
    (name = "find" → ∀ a ∈ args, a ∉ findWrites) ∧
    (name ≠ "python" → name ≠ "python3" → ∀ a ∈ args, argWrites name a = false) := by
  unfold segmentRefusal at h
  simp only at h
  by_cases h1 : name ∈ programs
  · simp only [h1, not_true_eq_false, ↓reduceIte] at h
    by_cases h2 : (name == "python" || name == "python3") = true
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (args == ["--version"] || args == ["-V"]) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at h2 h3
        refine ⟨h1, fun _ => h3, fun hg => ?_, fun hf => ?_, fun hn1 hn2 => ?_⟩ <;>
          rcases h2 with rfl | rfl <;> simp_all
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at h; cases h
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at h
      simp only [Bool.or_eq_true, beq_iff_eq, not_or] at h2
      by_cases h4 : (name == "git" && !(args.head?.any (· ∈ gitSubcommands))) = true
      · simp only [h4, ↓reduceIte] at h; cases h
      · simp only [h4, Bool.false_eq_true, ↓reduceIte] at h
        by_cases h5 : (name == "find" && args.any (· ∈ findWrites)) = true
        · simp only [h5, ↓reduceIte] at h; cases h
        · simp only [h5, Bool.false_eq_true, ↓reduceIte] at h
          refine ⟨h1, fun hv => by rcases hv with hv | hv <;> simp_all, fun hg => ?_, fun hf => ?_,
            fun _ _ a ha => ?_⟩
          · subst hg
            cases hh : args.head? with
            | none => simp [hh] at h4
            | some sub => exact ⟨sub, rfl, by simpa [hh] using h4⟩
          · subst hf
            intro a ha hw
            simp only [Bool.and_eq_true, beq_self_eq_true, true_and, List.any_eq_true,
              decide_eq_true_eq, not_exists, not_and] at h5
            exact h5 a ha hw
          · cases hw : args.find? (argWrites name) with
            | some b => rw [hw] at h; cases h
            | none =>
              have := List.find?_eq_none.mp hw a ha
              simpa using this
  · simp [h1] at h

/-- The gate's guarantee: a command Plan or Design runs is a chain of simple commands, each an
allowlisted program accepted by `_segment_refusal`. -/
theorem runs_only_allowed (posix : Bool) (cmd : Str) (h : runs posix cmd = true) :
    posix = true ∧ ∃ segs, segments cmd = .ok segs ∧
      ∀ seg ∈ segs, ∃ name args, seg = name :: args ∧ name ∈ programs ∧
        segmentRefusal seg = none := by
  unfold runs at h
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  obtain ⟨segs, hs, hall⟩ := allowed_segments cmd h.2
  refine ⟨h.1, segs, hs, fun seg hseg => ?_⟩
  have hr := hall seg hseg
  cases seg with
  | nil => simp [segmentRefusal] at hr
  | cons name args => exact ⟨name, args, rfl, (accepted_segment name args hr).1, hr⟩

/-! ## The lexer refuses what the shell would redirect, substitute or expand -/

/-- The characters `_UNQUOTED_REFUSED` names. -/
def refusedChars : List Char :=
  ['>', '<', '`', '$', '*', '?', '[', ']', '{', '}', '(', ')', '\\', '~', '#', '!', '\n', '\r']

/-- Where the shell is in a command: outside quotes, or inside single or double quotes. -/
inductive Quote where
  | out | single | double
  deriving DecidableEq, Repr

def Mode.quote : Mode → Quote
  | .single => .single
  | .double => .double
  | _ => .out

/-- The characters of a command the shell reads outside quotes. -/
def unquoted : Quote → Str → Str
  | _, [] => []
  | .single, c :: cs => if c == '\'' then unquoted .out cs else unquoted .single cs
  | .double, c :: cs => if c == '"' then unquoted .out cs else unquoted .double cs
  | .out, c :: cs =>
    if c == '\'' then unquoted .single cs
    else if c == '"' then unquoted .double cs
    else c :: unquoted .out cs

theorem unquotedRefused_none (c : Char) (h : c ∈ refusedChars) : unquotedRefused c ≠ none := by
  simp only [refusedChars, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl <;> simp [unquotedRefused]

/-- Whatever the state, a step from a mode outside quotes refuses a refused character. -/
theorem step_refuses (s : Lex) (c : Char) (hc : c ∈ refusedChars)
    (hm : s.mode = .normal ∨ s.mode = .afterPipe) : ∃ why, step s c = .error why := by
  have hn := unquotedRefused_none c hc
  have hq : c ≠ '\'' ∧ c ≠ '"' ∧ c ≠ ' ' ∧ c ≠ '\t' ∧ c ≠ '|' ∧ c ≠ ';' ∧ c ≠ '&' := by
    simp only [refusedChars, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl <;> decide
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hq
  cases hu : unquotedRefused c with
  | none => exact absurd hu hn
  | some why =>
    refine ⟨why, ?_⟩
    rcases hm with hm | hm
    · simp [step, hm, normalStep, h1, h2, h3, h4, h5, h6, h7, hu]
    · simp [step, hm, normalStep, h1, h2, h3, h4, h5, h6, h7, hu]

theorem Lex.endWord_mode (s : Lex) : s.endWord.mode = s.mode := by
  unfold Lex.endWord; split <;> rfl

/-- The shell's quote state after one character. -/
def nextQuote (q : Quote) (c : Char) : Quote :=
  match q with
  | .single => if c == '\'' then .out else .single
  | .double => if c == '"' then .out else .double
  | .out => if c == '\'' then .single else if c == '"' then .double else .out

theorem not_refused_of_none (c : Char) (h : unquotedRefused c = none) : c ∉ refusedChars :=
  fun hc => unquotedRefused_none c hc h

theorem normalStep_ok (s s' : Lex) (c : Char) (hm : s.mode = .normal)
    (h : normalStep s c = .ok s') :
    s'.mode.quote = nextQuote .out c ∧ (c != '\'' → c != '"' → c ∉ refusedChars) := by
  unfold normalStep at h
  by_cases h1 : c == '\''
  · simp only [h1, ↓reduceIte, Except.ok.injEq] at h; subst h
    exact ⟨by simp [Mode.quote, nextQuote, h1], fun h => by simp_all⟩
  by_cases h2 : c == '"'
  · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at h; subst h
    exact ⟨by simp [Mode.quote, nextQuote, h1, h2], fun _ h => by simp_all⟩
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at h
  have hq : nextQuote .out c = .out := by simp [nextQuote, h1, h2]
  rw [hq]
  refine ⟨?_, fun _ _ => ?_⟩
  · split at h
    · cases h; rw [Lex.endWord_mode, hm]; rfl
    split at h
    · cases h; rfl
    split at h
    · cases h; simp only [Lex.newSegment]; rw [Lex.endWord_mode, hm]; rfl
    split at h
    · cases h; rfl
    split at h
    · cases h
    · cases h; simp only [Lex.push]; rw [hm]; rfl
  · split at h
    · rename_i hs; simp only [Bool.or_eq_true, beq_iff_eq] at hs
      rcases hs with rfl | rfl <;> decide
    split at h
    · rename_i hs; simp only [beq_iff_eq] at hs; subst hs; decide
    split at h
    · rename_i hs; simp only [beq_iff_eq] at hs; subst hs; decide
    split at h
    · rename_i hs; simp only [beq_iff_eq] at hs; subst hs; decide
    split at h
    · cases h
    · rename_i hn; exact not_refused_of_none c hn

/-- One step keeps the lexer's quote state in line with the shell's, and never lets a refused
character through outside quotes. -/
theorem step_ok (s s' : Lex) (c : Char) (h : step s c = .ok s') :
    s'.mode.quote = nextQuote s.mode.quote c ∧
    (s.mode.quote = .out → c != '\'' → c != '"' → c ∉ refusedChars) := by
  unfold step at h
  cases hm : s.mode <;> simp only [hm] at h
  · -- normal
    obtain ⟨h1, h2⟩ := normalStep_ok s s' c hm h
    refine ⟨?_, fun _ => h2⟩
    rw [h1]; simp [Mode.quote, hm]
  · -- single
    split at h <;> cases h <;> simp_all [nextQuote, Mode.quote, Lex.push]
  · -- double
    split at h
    · cases h; simp_all [nextQuote, Mode.quote]
    split at h
    · cases h
    · cases h; simp_all [nextQuote, Mode.quote, Lex.push]
  · -- afterPipe
    split at h
    · cases h; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
      exact ⟨by simp [nextQuote, Mode.quote], fun _ _ _ => by decide⟩
    · obtain ⟨h1, h2⟩ := normalStep_ok _ s' c rfl h
      refine ⟨?_, fun _ => h2⟩
      rw [h1]; simp [Mode.quote]
  · -- afterAmp
    split at h
    · cases h; rename_i hc; simp only [beq_iff_eq] at hc; subst hc
      exact ⟨by simp [nextQuote, Mode.quote, Lex.newSegment], fun _ _ _ => by decide⟩
    · cases h

theorem unquoted_cons (q : Quote) (c : Char) (cs : Str) :
    unquoted q (c :: cs) =
      (if q = .out ∧ c ≠ '\'' ∧ c ≠ '"' then [c] else []) ++ unquoted (nextQuote q c) cs := by
  cases q <;> by_cases h1 : c = '\'' <;> by_cases h2 : c = '"' <;>
    simp_all [unquoted, nextQuote]

theorem foldl_clean : ∀ (cs : Str) (s s' : Lex), cs.foldlM step s = .ok s' →
    ∀ c ∈ unquoted s.mode.quote cs, c ∉ refusedChars := by
  intro cs
  induction cs with
  | nil => intro s s' _ c hc; simp [unquoted] at hc
  | cons d ds ih =>
    intro s s' h c hc
    simp only [List.foldlM_cons] at h
    cases hstep : step s d with
    | error e => rw [hstep] at h; cases h
    | ok t =>
      rw [hstep] at h
      obtain ⟨hq, hr⟩ := step_ok s t d hstep
      rw [unquoted_cons] at hc
      rcases List.mem_append.mp hc with hc | hc
      · split at hc
        · rename_i hcond
          simp only [List.mem_singleton] at hc; subst hc
          exact hr hcond.1 (by simpa using hcond.2.1) (by simpa using hcond.2.2)
        · cases hc
      · rw [← hq] at hc; exact ih t s' h c hc

/-- The lexer's guarantee: when it splits a command, nothing the shell reads outside quotes is
a redirection, a substitution, a wildcard, a brace, a subshell, a backslash, a home path, a
comment, a history mark or a line break. -/
theorem segments_unquoted_clean (cmd : Str) (segs : List (List String))
    (h : segments cmd = .ok segs) : ∀ c ∈ unquoted .out cmd, c ∉ refusedChars := by
  unfold segments at h
  cases hf : cmd.foldlM step {} with
  | error e => rw [hf] at h; cases h
  | ok s => exact foldl_clean cmd {} s hf

/-! ## DR-008: Plan and Design are read-only -/

open AutoSE.Tools.Stages in
/-- What a stage that reads only can do: each tool is a read-only tool (DR-025's git tools
among them), a background-process tool (`process_output` reads a process's output,
`stop_process` stops one this session started), or `run_command` behind the read-only gate,
which runs a chain of allowlisted simple commands with nothing redirected, substituted or
expanded outside quotes. -/
def ReadsOnly (n : String) : Prop :=
  (∀ t ∈ (stage n).tools, t ∈ readOnlyNames ∨ t ∈ backgroundNames ∨ t = "run_command") ∧
  canWrite (stage n) = false ∧ n ∈ Slips.readsOnlyStages ∧
  ∀ posix cmd, runs posix cmd = true → posix = true ∧ ∃ segs, segments cmd = .ok segs ∧
    (∀ seg ∈ segs, ∃ name args, seg = name :: args ∧ name ∈ programs ∧
      segmentRefusal seg = none) ∧
    ∀ c ∈ unquoted .out cmd, c ∉ refusedChars

theorem readsOnly_of (n : String)
    (ht : ∀ t ∈ (Stages.stage n).tools,
      t ∈ Stages.readOnlyNames ∨ t ∈ Stages.backgroundNames ∨ t = "run_command")
    (hw : Stages.canWrite (Stages.stage n) = false) (hr : n ∈ Slips.readsOnlyStages) :
    ReadsOnly n := by
  refine ⟨ht, hw, hr, fun posix cmd h => ?_⟩
  obtain ⟨hp, segs, hs, hall⟩ := runs_only_allowed posix cmd h
  exact ⟨hp, segs, hs, hall, segments_unquoted_clean cmd segs hs⟩

/-- DR-008: "A planning/review stage is read-only." Fixed by #59: Plan has no write or edit
tool, and its `run_command` runs only allowlisted read-only commands. That those programs, with
the options left to them, write nothing is what `tests/test_read_only_commands.py` checks on the
real programs. -/
@[dr_claim "DR-008.c4"]
theorem planning_stage_read_only : ReadsOnly "plan" :=
  readsOnly_of "plan" (by decide) (by decide) (by decide)

/-- DR-008: a design stage "may create or edit decision-record files only inside the recognized
decision-records directory." Fixed by #59: in this edition Design writes no decision record
(DR-054 is Pro's), and it creates or edits no file at all: no write tool, and the same read-only
gate on `run_command` as Plan. -/
@[dr_claim "DR-008.c3"]
theorem design_stage_writes_nothing : ReadsOnly "design" :=
  readsOnly_of "design" (by decide) (by decide) (by decide)

/-! ## DR-085 as amended for #59 -/

/-- DR-085 (amended, #59): `run_command` in Plan and Design runs only the listed programs, joined
with `|`, `||`, `&&` or `;`, and anything else is refused with a message saying to put the
change in the plan. -/
@[dr_claim "DR-085.c33"]
theorem only_the_list_runs :
    programs = ["ls", "cat", "head", "tail", "wc", "grep", "find", "git", "python",
      "python3", "pwd", "tree", "file", "stat"] ∧
    gitSubcommands = ["log", "show", "ls-files", "grep"] ∧
    (∀ cmd, runs true cmd = true → ∃ segs, segments cmd = .ok segs ∧
      ∀ seg ∈ segs, ∃ name args, seg = name :: args ∧ name ∈ programs ∧
        segmentRefusal seg = none) ∧
    (∀ stage why, ∃ pre, message stage why = pre ++ whereText stage) ∧
    has (whereText "Plan") "put the change in the plan" = true ∧
    has (whereText "Design") "Your design note is your reply" = true ∧
    refusal "ls | grep x || wc -l a && pwd ; cat a".toList = none := by
  refine ⟨rfl, rfl, fun cmd h => (runs_only_allowed true cmd h).2, fun stage why => ⟨_, rfl⟩,
    by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- DR-085 (amended, #59): the options the amendment lists are refused by name, written out or
abbreviated: the tables hold every one of them, and a simple command with any of them is
refused. Git also takes no format option and no `%`. That the list is complete for
each program is not something Lean can say; the DR says the list is what reading the options
found. -/
@[dr_claim "DR-085.c34"]
theorem writing_options_refused :
    ["-exec", "-execdir", "-ok", "-okdir", "-delete", "-fprint", "-fprint0", "-fprintf",
      "-fls"].all (· ∈ findWrites) = true ∧
    ["--output"].all (· ∈ optionsThatWrite "tree") = true ∧ shortThatWrite "tree" = ['o', 'R'] ∧
    ["--compile", "--uncompress", "--preserve-date"].all (· ∈ optionsThatWrite "file") = true ∧
    ['C', 'z', 'Z', 'p'].all (· ∈ shortThatWrite "file") = true ∧
    ["--output", "--ext-diff", "--open-files-in-pager", "--exec", "--show-signature", "--format",
      "--pretty", "--oneline", "--help", "--remerge-diff", "--diff-merges",
      "--dd"].all (· ∈ optionsThatWrite "git") = true ∧
    'O' ∈ shortThatWrite "git" ∧
    (∀ args, ∀ a ∈ args, a ∈ findWrites → segmentRefusal ("find" :: args) ≠ none) ∧
    (∀ name args, ∀ a ∈ args, name ≠ "python" → name ≠ "python3" → argWrites name a = true →
      segmentRefusal (name :: args) ≠ none) ∧
    argWrites "tree" "-aR" = true ∧ argWrites "file" "--comp" = true ∧
    argWrites "file" "-bp" = true ∧ argWrites "file" "--preserve" = true ∧
    argWrites "git" "--outp=x" = true ∧ argWrites "git" "-Ovim" = true ∧
    argWrites "git" "--he" = true ∧ argWrites "git" "--pret=short" = true ∧
    argWrites "git" "x%y" = true := by
  refine ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide,
    fun args a ha hw h => ?_,
    fun name args a ha h1 h2 hw h => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩
  · exact (accepted_segment "find" args h).2.2.2.1 rfl a ha hw
  · have := (accepted_segment name args h).2.2.2.2 h1 h2 a ha
    rw [hw] at this; cases this

/-- DR-085 (amended, #59): options that read a list of names or patterns from another file are
refused: `grep -f`/`--file`/`--exclude-from`, `git grep -f`/`--file`, `git ls-files -X`/
`--exclude-from`, `file -f`/`--files-from`, `wc --files0-from`, `find -files0-from` and
`tree --fromfile`/`--gitfile`, abbreviations and bundles included. -/
@[dr_claim "DR-085.c38"]
theorem list_files_refused :
    "-files0-from" ∈ findWrites ∧
    ["--file", "--exclude-from"].all (· ∈ optionsThatWrite "grep") = true ∧
    'f' ∈ shortThatWrite "grep" ∧
    "--files-from" ∈ optionsThatWrite "file" ∧ 'f' ∈ shortThatWrite "file" ∧
    "--files0-from" ∈ optionsThatWrite "wc" ∧
    ["--fromfile", "--gitfile"].all (· ∈ optionsThatWrite "tree") = true ∧
    ["--file", "--exclude-from"].all (· ∈ optionsThatWrite "git") = true ∧
    ['f', 'X'].all (· ∈ shortThatWrite "git") = true ∧
    refusal "git grep -f pats".toList = some "git -f" ∧
    refusal "git ls-files -X pats".toList = some "git -X" ∧
    refusal "git ls-files --exclude-from=pats".toList = some "git --exclude-from=pats" ∧
    refusal "tree --gitfile=pats".toList = some "tree --gitfile=pats" ∧
    refusal "grep -f pats a.py".toList = some "grep -f" ∧
    refusal "grep -rnf pats .".toList = some "grep -rnf" ∧
    refusal "grep --file=pats a.py".toList = some "grep --file=pats" ∧
    refusal "grep --fil pats a.py".toList = some "grep --fil" ∧
    refusal "file -f names".toList = some "file -f" ∧
    refusal "file --files-from names".toList = some "file --files-from" ∧
    refusal "wc --files0-from=names".toList = some "wc --files0-from=names" ∧
    refusal "grep -rn def .".toList = none := by decide +kernel

/-- DR-085 (amended, #59): with a POSIX shell, nothing the shell would redirect, substitute or
expand outside quotes gets through, and neither does a lone `&` or an unclosed quote. The quote
rules in `unquoted` are POSIX sh's; on Windows the gate runs nothing (`windows_runs_nothing`). -/
@[dr_claim "DR-085.c35"]
theorem shell_specials_refused :
    (∀ cmd segs, segments cmd = .ok segs → ∀ c ∈ unquoted .out cmd, c ∉ refusedChars) ∧
    (∀ s c, s.mode = .afterAmp → c ≠ '&' → step s c = .error "running in the background (&)") ∧
    (∀ s, s.mode = .normal → (normalStep s '&').toOption.map (·.mode) = some .afterAmp) ∧
    (∀ cmd s, cmd.foldlM step {} = .ok s → s.mode = .afterAmp →
      segments cmd = .error "running in the background (&)") ∧
    refusal "ls &".toList = some "running in the background (&)" ∧
    refusal "grep '>' a".toList = none ∧
    refusal "ls > a".toList = some "a redirection" ∧
    refusal "cat $(ls)".toList = some "a substitution" := by
  refine ⟨segments_unquoted_clean, fun s c hm hc => ?_, fun s hm => ?_, fun cmd s hf hm => ?_,
    by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · simp [step, hm, hc]
  · simp [normalStep, Except.toOption]
  · unfold segments; rw [hf]; simp only [bind, Except.bind, hm]; rfl

/-- DR-085 (amended, #59): `git status` and `git diff` are not on the list; the git tools run
git with `GIT_OPTIONAL_LOCKS=0`; Python runs only for its version. -/
@[dr_claim "DR-085.c36"]
theorem git_index_and_python :
    "status" ∉ gitSubcommands ∧ "diff" ∉ gitSubcommands ∧
    (∀ upper env, Env.get (Env.gitEnv upper env) "GIT_OPTIONAL_LOCKS" = some "0") ∧
    (∀ args, segmentRefusal ("python" :: args) = none → args = ["--version"] ∨ args = ["-V"]) ∧
    (∀ args, segmentRefusal ("python3" :: args) = none → args = ["--version"] ∨ args = ["-V"]) :=
  ⟨by decide, by decide, fun upper env => (Env.git_env upper env).1,
   fun args h => (accepted_segment "python" args h).2.1 (Or.inl rfl),
   fun args h => (accepted_segment "python3" args h).2.1 (Or.inr rfl)⟩

/-- DR-085 (amended, #59): where the shell is not POSIX sh, Plan and Design run no command at all,
and the refusal says why. -/
@[dr_claim "DR-085.c37"]
theorem windows_runs_nothing :
    (∀ cmd, runs false cmd = false) ∧
    (∀ stage after, ∃ pre, notPosixMessage stage after = pre ++ after) ∧
    has (notPosixMessage "Plan" "") "cmd.exe quotes differently" = true :=
  ⟨fun cmd => by simp [runs], fun stage after => ⟨_, rfl⟩, by decide +kernel⟩

/-- Examples: what Plan may and may not run. -/
example :
    refusal "ls -la".toList = none ∧
    refusal "cat a.py | grep def | head -n 1".toList = none ∧
    refusal "git log -1 && git show --stat HEAD".toList = none ∧
    refusal "grep -rn 'def f(' .".toList = none ∧
    refusal "python3 --version".toList = none ∧
    refusal "make".toList = some "make is not on the read-only list" ∧
    refusal "npm install".toList = some "npm is not on the read-only list" ∧
    refusal "python -c \"open('x','w')\"".toList = some "python may run only as --version" ∧
    refusal "echo x > a.py".toList = some "a redirection" ∧
    refusal "ls *.py".toList = some "a wildcard" ∧
    refusal "git status".toList = some "git status is not on the read-only list" ∧
    refusal "git log --outp=x".toList = some "git --outp=x" ∧
    refusal "git log --oneline".toList = some "git --oneline" ∧
    refusal "find . -delete".toList = some "find -delete" ∧
    refusal "tree -aR".toList = some "tree -aR" ∧
    refusal "ls &".toList = some "running in the background (&)" ∧
    refusal "ls && ".toList = some "an empty command" := by decide +kernel

end AutoSE.Tools.ReadOnly
