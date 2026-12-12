/-
The typed errors of `src/logic/errors.py` that carry more than a message (DR-009, DR-030): what
each constructor stores. `MalformedToolCallError` is in `AgentLoop/Malformed.lean`.
-/
import AutoSEModel.Trace

namespace AutoSE.Errors

/-- `StageExecutionError`: the stage that failed, why, and whether running it again could help.
py_state logic.errors.StageExecutionError: stage=stage, detail=detail, recoverable=recoverable
py_model_only text: `str(exc)`, the message `Exception.__init__` keeps, not an attribute -/
structure StageError where
  stage : String
  detail : String
  recoverable : Bool
  text : String
  deriving DecidableEq, Repr

/-- `StageExecutionError.__init__`: the message names the stage; `recoverable` defaults to true. -/
@[py_mirror "logic.errors.StageExecutionError.__init__"]
def StageError.make (stage message : String) (recoverable : Bool := true) : StageError :=
  ⟨stage, message, recoverable, stage ++ " stage failed: " ++ message⟩

/-- `WorkflowBoundExhausted`, and so `IterationBudgetExhausted` and `TimeBudgetExhausted`: a
runner bound stopped the work, in which stage and after how many iterations.
py_state logic.errors.WorkflowBoundExhausted: stage=stage, iterations=iterations
py_model_only text: `str(exc)`, the message `Exception.__init__` keeps, not an attribute -/
structure BoundExhausted where
  stage : String
  iterations : Nat
  text : String
  deriving DecidableEq, Repr

/-- `WorkflowBoundExhausted.__init__`: `stage` defaults to `""`, `iterations` to 0. -/
@[py_mirror "logic.errors.WorkflowBoundExhausted.__init__"]
def BoundExhausted.make (message : String) (stage : String := "") (iterations : Nat := 0) :
    BoundExhausted :=
  ⟨stage, iterations, message⟩

/-- `RunCancelled`: the person stopped the run, in which stage, and what the Adapter said.
py_state logic.errors.RunCancelled: stage=stage, reason=reason
py_model_only text: `str(exc)`, the message `Exception.__init__` keeps, not an attribute -/
structure Cancelled where
  stage : String
  reason : String
  text : String
  deriving DecidableEq, Repr

/-- `RunCancelled.__init__`: `stage` and `reason` default to `""`. -/
@[py_mirror "logic.errors.RunCancelled.__init__"]
def Cancelled.make (message : String) (stage : String := "") (reason : String := "") :
    Cancelled :=
  ⟨stage, reason, message⟩

end AutoSE.Errors
