/-
Where auto-approval comes from (DR-012): the configuration's `approval` section
(`src/logic/config.py`), the adapters' `--yes` flag (`src/gui/cli.py`, `src/tui/cli.py`), and
`Session.from_setup`, which builds an `AutoApproveGate` when the adapter passes no gate
(`src/logic/session.py`).
-/
import AutoSEModel.Approval.GateClaims

namespace AutoSE.Approval.Config

open AutoSE.Approval.Gate

/-- The `approval:` section of one YAML file: the keys it names. -/
structure ApprovalSection where
  autoApprove : Option Bool := none
  authorizedBy : Option String := none
  deriving DecidableEq, Repr

/-- `_deep_merge(user, workspace)` on the `approval:` mapping: the workspace file's keys win. -/
@[py_mirror "logic.config._deep_merge" "logic.config._overlay_workspace_config"]
def merge (base overlay : ApprovalSection) : ApprovalSection :=
  { autoApprove := overlay.autoApprove <|> base.autoApprove,
    authorizedBy := overlay.authorizedBy <|> base.authorizedBy }

/-- `_from_document`'s `auto_approve`, refused without `authorized_by`; then the adapter's
`config.auto_approve or args.auto_approve`. `none` is the `ConfigurationError`. -/
@[py_mirror "logic.config.load_config" "logic.config._from_document"]
def autoApprove (cliYes : Bool) (userFile workspaceFile : ApprovalSection) : Option Bool :=
  let s := merge userFile workspaceFile
  let on := s.autoApprove.getD false
  if on && AutoSE.Approval.strip (s.authorizedBy.getD "").toList == [] then none
  else some (cliYes || on)

/-- `AutoApproveGate(authorized_by=…)`. -/
@[py_mirror "logic.common.approval.AutoApproveGate"]
def autoGate (who : String) : Gate := fun _ => .decides (Decision.allow ("auto-approved for this run by " ++ who))

/-- `Session.from_setup`: with no gate from the adapter, `auto_approve` builds `AutoApproveGate`. -/
@[py_mirror "logic.session.Session.from_setup"]
def sessionGate (adapterGate : Option Gate) (auto : Bool) (who : String) : Option Gate :=
  match adapterGate with
  | some g => some g
  | none => if auto then some (autoGate who) else none

end AutoSE.Approval.Config
