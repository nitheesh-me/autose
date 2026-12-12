/-
Character-level text helpers for the approval model: Python's `str.strip()` on ASCII whitespace,
and `background_form` in `src/logic/common/processes.py` (DR-062).

Until 2026-12-12 this file also mirrored `_split_chain`, `_SHELL_SYNTAX`,
`_without_output_shaping` and `shlex.split`, the pieces of the old derivation of a command's
leading words. DR-048's amendment (GHSA-6r79-m84v-487c, GHSA-h364-hrpq-qcrq) removed them from
the Python; what replaced them is in `AutoSEModel.Allowance`.
-/
import AutoSEModel.Allowance

namespace AutoSE.Approval

abbrev Str := List Char

/-- ASCII part of Python's `\s` / `str.isspace()`. -/
def isWs (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b' || c == '\x0c' ||
  (c.toNat ≥ 0x1c && c.toNat ≤ 0x1f)

def lstrip (s : Str) : Str := s.dropWhile isWs
def rstrip (s : Str) : Str := (s.reverse.dropWhile isWs).reverse
/-- `str.strip()`. -/
def strip (s : Str) : Str := rstrip (lstrip s)

/-! ## `background_form` -/

def lstripNohup (s : Str) : Str :=
  let t := lstrip s
  match t with
  | 'n' :: 'o' :: 'h' :: 'u' :: 'p' :: c :: r => if isWs c then lstrip (c :: r) else s
  | _ => s

/-- `_TRAILING_AMPERSAND = (?<![&>|\\])&\s*$`: the last non-space character is a `&` not
preceded by `&`, `>`, `|` or `\`. Then `.sub("", …).rstrip()`, `_LEADING_NOHUP.sub(…, count=1)`,
`.strip()`, and `None` for an empty result. -/
@[py_mirror "logic.common.processes.background_form"]
def backgroundForm (command : Str) : Option Str :=
  let t := rstrip command
  match t.reverse with
  | '&' :: before =>
    if (match before with
        | p :: _ => p == '&' || p == '>' || p == '|' || p == '\\'
        | [] => false) then none
    else
      let stripped := strip (lstripNohup (rstrip before.reverse))
      if stripped = [] then none else some stripped
  | _ => none

end AutoSE.Approval
