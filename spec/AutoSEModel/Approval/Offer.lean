/-
`offer_for`, `standing_for` and `allowance_for_rule` (`src/logic/common/allowances.py`,
DR-048 as amended on 2026-12-12) over the character-level `AutoSE.Allowance.normalise` and
`AutoSE.Allowance.onceReason`.

`urlparse(url).hostname` and the `_HOST` regex are oracles (`Url`): nothing here depends on how a
URL is parsed, only on the host it yields. A once-only reason is kept as a value (`Once`) rather
than as its English sentence.
-/
import AutoSEModel.Approval.Shell

namespace AutoSE.Approval

open AutoSE.Allowance (normalise onceReason Why)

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
  /-- `cwd` when it is a string or absent (`none`). -/
  cwd : Option String := none
  deriving DecidableEq, Repr, Inhabited

/-- The oracles: `urlparse(u).hostname` (already lower case, `none` for no host), the `_HOST`
regex, and `commands_confined()`, whether commands run in a sandbox here (DR-086). -/
structure Url where
  hostOf : String → Option String
  hostOk : String → Bool
  sandboxed : Bool := true

/-- Why a call can only be once: no command, no host, another directory, or what
`_once_reason` found. -/
inductive Once where
  | noCommand | noHost | otherCwd | command (w : Why) | noSandbox
  deriving DecidableEq, Repr

/-- `_default_cwd`: no `cwd`, or `""` or `"."`. -/
@[py_mirror "logic.common.allowances._default_cwd"]
def defaultCwd : Option String → Bool
  | none => true
  | some s => s == "" || s == "."

/-- `normalise` on strings. -/
def norm (c : String) : String := String.ofList (normalise c.toList)

/-- `_offer(request).every`: the offer from the call alone, whether or not there is a sandbox. -/
@[py_mirror "logic.common.allowances._offer"]
def textOffer (url : Url) (r : Req) : Except Once (List Allow) :=
  if r.tool == "run_command" then
    match r.command with
    | none => .error .noCommand
    | some c =>
      if strip c.toList = [] then .error .noCommand
      else if !defaultCwd r.cwd then .error .otherCwd
      else match onceReason c.toList with
        | some w => .error (.command w)
        | none => .ok [⟨"run_command", norm c⟩]
  else if r.tool == "fetch_url" then
    match r.url.bind url.hostOf with
    | some h => if h = "" then .error .noHost else .ok [⟨"fetch_url", h⟩]
    | none => .error .noHost
  else .ok [⟨r.tool, ""⟩]

/-- `offer_for(request).every`, or why it can only be once. Without a sandbox a command is
never offered a standing yes (GHSA-29vr-ww96-qrqg). -/
@[py_mirror "logic.common.allowances.offer_for" "logic.common.allowances.AllowanceOffer.every"]
def offerFor (url : Url) (r : Req) : Except Once (List Allow) :=
  if r.tool == "run_command" && !url.sandboxed then .error .noSandbox else textOffer url r

/-- An offer `offer_for` makes is the offer from the call alone. -/
theorem offerFor_ok_text (url : Url) (r : Req) (e : List Allow) (h : offerFor url r = .ok e) :
    textOffer url r = .ok e := by
  unfold offerFor at h
  split at h
  · cases h
  · exact h

/-- With a sandbox, `offer_for` is the offer from the call alone. -/
theorem offerFor_sandboxed (url : Url) (r : Req) (hs : url.sandboxed = true) :
    offerFor url r = textOffer url r := by
  simp [offerFor, hs]

/-- `standing_for(request, allowances)`: the call's own offer, when an equal allowance (same
tool, same pattern) is held. -/
@[py_mirror "logic.common.allowances.standing_for"]
def standingFor (url : Url) (r : Req) (held : List Allow) : Option Allow :=
  match offerFor url r with
  | .ok (a :: _) => if held.contains a then some a else none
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
  | empty | once (o : Once) | badHost | notAllowed
  deriving DecidableEq, Repr

/-- `allowance_for_rule(tool, pattern)`. -/
@[py_mirror "logic.common.allowances.allowance_for_rule"]
def allowanceForRule (url : Url) (tool pattern : String) : Except RuleError Allow :=
  let p := String.ofList (strip pattern.toList)
  if tool == "run_command" then
    -- `pattern.strip(_ENDS)`: stripped as `normalise` strips.
    let q := String.ofList (AutoSE.Allowance.stripEnds pattern.toList)
    if q.toList = [] then .error .empty
    else match textOffer url ⟨tool, some q, none, none⟩ with
      | .ok (a :: _) => .ok a
      | .ok [] => .error (.once .noCommand)  -- unreachable: an offer is never empty
      | .error o => .error (.once o)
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
