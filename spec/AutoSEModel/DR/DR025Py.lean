/-
DR-025 rules proved against the extracted Python (`spec/PyExtracted`, `scripts/pyextract`).
-/
import AutoSEModel.Trace
import PyExtracted.Src.Logic.Workflows.Stages

namespace AutoSE.DR.DR_025

/-- "`_read_only()` in `workflows/stages.py` now returns `READ_ONLY_TOOL_NAMES` rather than
restating a list" (DR-025.c13): the extracted `_read_only` is the catalog's list, returned. -/
@[dr_claim "DR-025.c13"]
theorem read_only_is_the_catalog_list :
    Py.«logic».«workflows».«stages».«_read_only» =
      pure Py.«logic».«common».«tools».«READ_ONLY_TOOL_NAMES» := rfl

end AutoSE.DR.DR_025
