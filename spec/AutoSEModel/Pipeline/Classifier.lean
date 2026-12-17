/-
The tier classifier's reading of a model reply: `TaskClassifier.classify`, `_read` and `_scan`
in `src/logic/classifier.py` (DR-003).

The model call is an oracle: it either raised (`none`) or returned `content` and `reasoning`.
JSON parsing is an oracle too (`json`: what `_read_json` found, if anything). The prose scan
is mirrored at word level: the text is lower-cased and split on single spaces, and each of
`_TEXT_HINTS` is tested in order. The hints are whole words, except two two-word phrases
(`simple question`, `one line`/`one-line`) and the prefix `architect\w*`. The differential test
generates prose from a vocabulary joined by single spaces, which is where this word view and
the `\b` regexes agree.
-/
import AutoSEModel.Trace
import PyExtracted.Prelude
import AutoSEModel.Tier

namespace AutoSE.Pipeline.Classifier

open AutoSE

abbrev Word := String

/-- `str.lower()`: Unicode. -/
def lowerW (w : Word) : Word := Py.Str.lower w

/-- `\w` in a `str` pattern: Unicode. -/
def isWordChar (c : Char) : Bool := Py.Str.isalnumChar c || c == '_'

/-- `\barchitect\w*\b` on one word. -/
def architectWord (w : Word) : Bool :=
  let cs := w.toList
  cs.take 9 == "architect".toList && (cs.drop 9).all isWordChar

/-- Hint `i` of `_TEXT_HINTS` matches somewhere in the (lower-cased) words. -/
def hintMatches (ws : List Word) : Nat → Bool
  | 0 => ws.contains "forge"
  | 1 => ws.contains "craft"
  | 2 => ws.contains "spark"
  | 3 => ws.any architectWord
  | 4 => ws.contains "redesign" || ws.contains "refactor" || ws.contains "restructure"
  | 5 => ws.contains "implement" || ws.contains "feature" || ws.contains "bug"
  | 6 => ws.contains "trivial" || ws.contains "one-line" ||
         (ws.zip ws.tail).any (fun p => p == ("simple", "question") || p == ("one", "line"))
  | _ => false

def hintTier : Nat → Tier
  | 0 => .forge | 1 => .craft | 2 => .spark | 3 => .forge | 4 => .forge | 5 => .craft
  | _ => .spark

/-- `_scan`: the first hint, in order, that matches. -/
@[py_mirror "logic.classifier.TaskClassifier._scan"]
def scan (words : List Word) : Option Tier :=
  let ws := words.map lowerW
  ((List.range 7).find? (hintMatches ws)).map hintTier

inductive Source where
  | model | textScan | fallback
  deriving DecidableEq, Repr

/-- `_read`: JSON first, then a scan of the content, then of the reasoning, then `DEFAULT_TIER`.
Empty content (or reasoning) is skipped, as `if text:` does. -/
@[py_mirror "logic.classifier.TaskClassifier._read"]
def read (json : Option Tier) (content reasoning : List Word) : Tier × Source :=
  match (if content.isEmpty then none else json) with
  | some t => (t, .model)
  | none =>
    match (if content.isEmpty then none else scan content) with
    | some t => (t, .textScan)
    | none =>
      match (if reasoning.isEmpty then none else scan reasoning) with
      | some t => (t, .textScan)
      | none => (.craft, .fallback)

/-- `classify`: an empty prompt or a failed call falls back; otherwise `_read`. -/
@[py_mirror "logic.classifier.TaskClassifier.classify"]
def classify (promptEmpty : Bool) (reply : Option (Option Tier × List Word × List Word)) :
    Tier × Source :=
  if promptEmpty then (.craft, .fallback) else
  match reply with
  | none => (.craft, .fallback)
  | some (json, content, reasoning) => read json content reasoning

/-- `DEFAULT_TIER` is the middle of the ordered tiers. -/
theorem default_is_mid : Tier.craft.rank * 2 = Tier.spark.rank + Tier.forge.rank := rfl

/-- DR-003: an unparsable structured reply falls back to a deterministic text scan, and total
failure lands on the mid tier. -/
@[dr_claim "DR-003.c2"]
theorem fallback_scan_then_mid (promptEmpty : Bool)
    (reply : Option (Option Tier × List Word × List Word)) :
    -- unparsable JSON, non-empty prose: the scan decides
    (∀ c r, c ≠ [] → classify false (some (none, c, r)) =
      match scan c with
      | some t => (t, .textScan)
      | none => match (if r.isEmpty then none else scan r) with
        | some t => (t, .textScan) | none => (.craft, .fallback)) ∧
    -- nothing usable: the middle tier
    ((classify promptEmpty reply).2 = .fallback → (classify promptEmpty reply).1 = .craft) := by
  constructor
  · intro c r hc
    have : c.isEmpty = false := by cases c <;> simp_all
    simp [classify, read, this]
  · simp only [classify]
    split
    · simp
    · split
      · simp
      · simp only [read]
        split
        · simp
        · split
          · simp
          · split <;> simp

/-- The scan is deterministic and ordered: "not a simple change, refactor it" reads as forge,
not spark, because the forge hints are tried first. -/
theorem scan_order : scan ["Refactor", "this", "simple", "question"] = some .forge := by
  decide +kernel

end AutoSE.Pipeline.Classifier
