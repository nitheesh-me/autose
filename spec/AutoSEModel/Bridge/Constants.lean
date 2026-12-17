/-
Bridges (`@[py_refines]`) for module constants: the value translated mechanically from the Python
(`spec/PyExtracted`) is the one the model's mirror names, so every claim proved with the mirror holds
of the translated code.
-/
import AutoSEModel.Trace
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Dashboard.Processes
import AutoSEModel.Dashboard.Automation
import AutoSEModel.Dashboard.Desk
import AutoSEModel.DR.DR069
import PyExtracted.Src.Gui.Automation
import PyExtracted.Src.Logic.Common.Approval

namespace AutoSE.Bridge.Constants

@[py_refines "logic.common.execution.TOOL_PREVIEW_CHARS"]
theorem tool_preview_chars :
    Py.«logic».«common».«execution».«TOOL_PREVIEW_CHARS» = (AutoSE.Dashboard.Facts.previewChars : Int) := rfl

@[py_refines "logic.common.browse.MAX_SHOWN_BYTES"]
theorem max_shown_bytes :
    Py.«logic».«common».«browse».«MAX_SHOWN_BYTES» = (AutoSE.Dashboard.Facts.maxShown : Int) := rfl

@[py_refines "logic.common.processes.MAX_OUTPUT_LINES"]
theorem max_output_lines :
    Py.«logic».«common».«processes».«MAX_OUTPUT_LINES» =
      (AutoSE.Dashboard.Processes.maxOutputLines : Int) := rfl

@[py_refines "logic.common.processes.MAX_RUNNING_PER_SESSION"]
theorem max_running_per_session :
    Py.«logic».«common».«processes».«MAX_RUNNING_PER_SESSION» =
      (AutoSE.Dashboard.Processes.maxRunning : Int) := rfl

@[py_refines "logic.automation.OUTPUT_LIMIT"]
theorem output_limit :
    Py.«logic».«automation».«OUTPUT_LIMIT» = (AutoSE.Dashboard.Automation.outputLimit : Int) := rfl

@[py_refines "gui.bridge.MAX_OPEN_SESSIONS"]
theorem max_open_sessions :
    Py.«gui».«bridge».«MAX_OPEN_SESSIONS» = (AutoSE.Dashboard.Desk.maxOpen : Int) := rfl

@[py_refines "logic.common.approval.APPROVAL_REQUIRED_TOOLS"]
theorem approval_required_tools :
    Py.«logic».«common».«approval».«APPROVAL_REQUIRED_TOOLS» = AutoSE.Dashboard.Processes.gated := by
  decide +kernel

@[py_refines "logic.workflows.named_files._HEADING"]
theorem heading :
    Py.«logic».«workflows».«named_files».«_HEADING» = AutoSE.DR.DR_069.heading := rfl

end AutoSE.Bridge.Constants
