/-
`offer_for`, `standing_for`, `_chain_patterns`, `_command_pattern` and `allowance_for_rule`
(`src/logic/common/allowances.py`, DR-048, DR-050, DR-052) over the character-level mirrors of
`AutoSEModel.Approval.Shell`, with `AutoSE.Allowance.patternFrom` for the word level.

`urlparse(url).hostname` and the `_HOST` regex are oracles (`Url`): nothing here depends on how a
URL is parsed, only on the host it yields. A once-only reason is kept as a value (`Once`) rather
than as its English sentence; only whether a part's reason starts with "it " matters to the
chain note.
-/
import AutoSEModel.Approval.Shell

namespace AutoSE.Approval

open AutoSE.Allowance (Pattern patternFrom)

/-- An `Allowance`: a tool, narrowed by a pattern (`""` for the whole tool). -/
structure Allow where
  tool : String
  pattern : String
  deriving DecidableEq, Repr, Inhabited

/-- `Allowance.key`: `f"{tool}:{pattern}"`, the identity every comparison uses. -/
def Allow.key (a : Allow) : String := a.tool ++ ":" ++ a.pattern

/-- The arguments of an `ApprovalRequest` that `offer_for` reads: `command` and `url` when they
are strings. -/
structure Req where
  tool : String
  command : Option String := none
  url : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The URL oracles: `urlparse(u).hostname` (already lower case, `none` for no host) and the
`_HOST` regex. -/
structure Url where
  hostOf : String → Option String
  hostOk : String → Bool

/-- Why a command part has no pattern: `it` when the Python reason starts with "it " (shell
syntax, unsplittable, empty, environment assignment), `named` otherwise (find actions and every
`_pattern_from` reason, which start with the program's name). -/
inductive Why where
  | it | named
  deriving DecidableEq, Repr

/-- The note of a chain that can only be once: the first failing part, the name it is called
by (`words[0]`, else `part.split()[0]`), whether there was more than one part, and why. -/
structure Note where
  part : Str
  name : String
  chained : Bool
  why : Why
  deriving DecidableEq, Repr

inductive Once where
  | noCommand | noHost | chain (n : Note)
  deriving DecidableEq, Repr

def findActions : List String :=
  ["-exec", "-execdir", "-ok", "-okdir", "-delete", "-fprint", "-fprint0", "-fprintf", "-fls"]

/-- `_command_pattern(part)`. -/
@[py_mirror "logic.common.allowances._command_pattern"]
def commandPattern (part : Str) : Except Why Pattern :=
  let c := withoutOutputShaping part
  if hasSyntax c then .error .it
  else match shlexSplit c with
    | none => .error .it
    | some [] => .error .it
    | some (w :: ws) =>
      if w.toList.contains '=' && !w.startsWith "=" then .error .it
      else if w == "find" && (w :: ws).any (· ∈ findActions) then .error .named
      else match patternFrom (w :: ws) with
        | some p => .ok p
        | none => .error .named

/-- The words a part is known by in a note. -/
def partName (part : Str) : String :=
  match (shlexSplit (withoutOutputShaping part)).getD [] with
  | w :: _ => w
  | [] => String.ofList ((lstrip part).takeWhile (fun c => !isWs c))

/-- `cd` with at most one argument and no shell syntax decides nothing (DR-052). -/
def neutralPart (part : Str) : Bool :=
  let words := (shlexSplit (withoutOutputShaping part)).getD []
  words.head? == some "cd" && words.length ≤ 2 && !hasSyntax part

def chainGo (chained : Bool) : List Str → List Pattern → Except Note (List Pattern)
  | [], acc => .ok (if acc = [] then [["cd"]] else acc)
  | p :: ps, acc =>
    if neutralPart p then chainGo chained ps acc
    else match commandPattern p with
      | .error why => .error ⟨p, partName p, chained, why⟩
      | .ok found => chainGo chained ps (if found ∈ acc then acc else acc ++ [found])

/-- `_chain_patterns(command)`. -/
@[py_mirror "logic.common.allowances._chain_patterns"]
def chainPatterns (command : Str) : Except Note (List Pattern) :=
  let parts := splitChain command
  chainGo (parts.length > 1) parts []

def joinWords (p : Pattern) : String := " ".intercalate p

/-- `offer_for(request).every`, or why it can only be once. -/
@[py_mirror "logic.common.allowances.offer_for" "logic.common.allowances.AllowanceOffer.every"]
def offerFor (url : Url) (r : Req) : Except Once (List Allow) :=
  if r.tool == "run_command" then
    match r.command with
    | none => .error .noCommand
    | some c =>
      if strip c.toList = [] then .error .noCommand
      else match chainPatterns ((backgroundForm c.toList).getD c.toList) with
        | .error n => .error (.chain n)
        | .ok ps => .ok (ps.map (fun p => ⟨"run_command", joinWords p⟩))
  else if r.tool == "fetch_url" then
    match r.url.bind url.hostOf with
    | some h => if h = "" then .error .noHost else .ok [⟨"fetch_url", h⟩]
    | none => .error .noHost
  else .ok [⟨r.tool, ""⟩]

/-- `standing_for(request, allowances)`. A dict by key, so the last allowance with a key wins. -/
@[py_mirror "logic.common.allowances.standing_for"]
def standingFor (url : Url) (r : Req) (held : List Allow) : Option Allow :=
  match offerFor url r with
  | .ok (first :: rest) =>
    if (first :: rest).all (fun n => held.any (·.key == n.key)) then
      held.reverse.find? (·.key == first.key)
    else none
  | _ => none

/-- `Allowance.covers`: this allowance alone answers the request. -/
@[py_mirror "logic.common.allowances.Allowance.covers"]
def covers (url : Url) (a : Allow) (r : Req) : Bool := standingFor url r [a] == some a

/-- `needle in haystack` for strings. -/
def infixOf (needle hay : Str) : Bool :=
  (List.range (hay.length + 1)).any (fun i => needle.isPrefixOf (hay.drop i))

/-- The tools a rule may name as a whole (`_WHOLE_TOOLS`). -/
def wholeTools : List String := ["web_search", "write_file", "edit_file"]

/-- Why a rule written by hand is refused. -/
inductive RuleError where
  | empty | chain | once (o : Once) | unsplittable | writeThat (pattern : String) | badHost
  | notAllowed
  deriving DecidableEq, Repr

/-- `allowance_for_rule(tool, pattern)`. -/
@[py_mirror "logic.common.allowances.allowance_for_rule"]
def allowanceForRule (url : Url) (tool pattern : String) : Except RuleError Allow :=
  let p := String.ofList (strip pattern.toList)
  if tool == "run_command" then
    if p.toList = [] then .error .empty
    else match offerFor url ⟨tool, some p, none⟩ with
      | .ok (_ :: _ :: _) => .error .chain
      | .error o => .error (.once o)
      | .ok [] => .error (.once .noCommand)  -- unreachable: an offer is never empty
      | .ok [a] =>
        match shlexSplit (withoutOutputShaping p.toList) with
        | none => .error .unsplittable
        | some ws => if a.pattern == joinWords ws then .ok a else .error (.writeThat a.pattern)
  else if tool == "fetch_url" then
    let low := p.toLower
    let host := if infixOf "://".toList low.toList then (url.hostOf low).getD "" else low
    if url.hostOk host then .ok ⟨tool, host⟩ else .error .badHost
  else if tool ∈ wholeTools then .ok ⟨tool, ""⟩
  else .error .notAllowed

/-- `recheck_rule`: a stored rule must pass `allowance_for_rule` and come back as written. -/
@[py_mirror "logic.saved_allowances.recheck_rule"]
def recheckRule (url : Url) (tool pattern : String) : Except RuleError Allow :=
  match allowanceForRule url tool pattern with
  | .ok a => if a.pattern == pattern then .ok a else .error .notAllowed
  | .error e => .error e

/-- `_recheck_all`: the rules kept (first of each key) and how many were dropped. -/
@[py_mirror "logic.saved_allowances._recheck_all"]
def recheckAll (url : Url) (pairs : List (String × String)) : List Allow × Nat :=
  pairs.foldl (fun (kept, dropped) (t, p) =>
    match recheckRule url t p with
    | .ok a => (if kept.any (·.key == a.key) then kept else kept ++ [a], dropped)
    | .error _ => (kept, dropped + 1)) ([], 0)

end AutoSE.Approval
