/-
The `tool_call_malformed` event's payload (DR-039, #110): what `BaseAgent._iterate` emits when a
round raises `MalformedToolCallError` and the loop asks again (`src/logic/common/agent.py`), and
the error itself (`src/logic/errors.py`). The loop around it is `AgentLoop/Loop.lean`, whose
`toolCallMalformed round attempt` event this file fills in with the message and the reason.
-/
import AutoSEModel.Trace

namespace AutoSE.AgentLoop.Malformed

/-- `MalformedToolCallError(message, reason=reason)`: the message is what the model is told; the
reason, when given, is the same in a few words for the person.
py_model_only message: `str(exc)`, the message `Exception.__init__` keeps, not an attribute -/
structure MalformedError where
  message : String
  reason : String
  deriving DecidableEq, Repr

/-- `MalformedToolCallError.__init__`: `reason` defaults to `""`. -/
@[py_mirror "logic.errors.MalformedToolCallError" "logic.errors.MalformedToolCallError.__init__"]
def MalformedError.make (message : String) (reason : String := "") : MalformedError :=
  ⟨message, reason⟩

/-- The characters `str.split()` splits on (`str.isspace`). -/
def pySpace (c : Char) : Bool :=
  let n := c.toNat
  (9 ≤ n && n ≤ 13) || (28 ≤ n && n ≤ 32) || n == 0x85 || n == 0xA0 || n == 0x1680 ||
    (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 || n == 0x2029 || n == 0x202F || n == 0x205F ||
    n == 0x3000

/-- `str.split()`: the runs of non-space characters. -/
def words (cs : List Char) : List (List Char) :=
  let step := fun (acc : List (List Char) × List Char) (c : Char) =>
    if pySpace c then (if acc.2.isEmpty then acc else (acc.1 ++ [acc.2], [])) else (acc.1, acc.2 ++ [c])
  let r := cs.foldl step ([], [])
  if r.2.isEmpty then r.1 else r.1 ++ [r.2]

/-- `" ".join(str(exc).split())[:240]`. -/
def detail (message : String) : String :=
  String.ofList ((List.intercalate [' '] (words message.toList)).take 240)

/-- The `tool_call_malformed` event: its message and the payload fields. -/
structure Payload where
  message : String
  stage : String
  round : Nat
  attempt : Nat
  reason : String
  deriving DecidableEq, Repr

/-- The `except MalformedToolCallError as exc` branch of `BaseAgent._iterate`, when it retries:
`self._emit("tool_call_malformed", detail, stage=..., round=..., attempt=..., reason=exc.reason)`. -/
@[py_mirror "logic.common.agent.BaseAgent._iterate"]
def emitted (stage : String) (round attempt : Nat) (exc : MalformedError) : Payload :=
  ⟨detail exc.message, stage, round, attempt, exc.reason⟩

/-- DR-039.c12: "For that, `tool_call_malformed` also carries `reason`: the error's words for the
person, empty when it has none." The event's `reason` is the error's own `reason`, whatever the
message; an error raised without one carries `""`. -/
@[dr_claim "DR-039.c12"]
theorem malformed_event_carries_reason (stage : String) (round attempt : Nat) (message : String) :
    (∀ reason, (emitted stage round attempt (MalformedError.make message reason)).reason = reason) ∧
    (emitted stage round attempt (MalformedError.make message)).reason = "" :=
  ⟨fun _ => rfl, rfl⟩

/-- A reply stopped for repeating itself: the message is advice for the model, the reason is what
the person is told. -/
theorem repeated_reply_reason :
    let p := emitted "plan" 2 1 (MalformedError.make
      "The reply kept repeating itself.\n Write the tool call once." "kept repeating itself")
    p.reason = "kept repeating itself" ∧
      p.message = "The reply kept repeating itself. Write the tool call once." := by
  decide +kernel

end AutoSE.AgentLoop.Malformed
