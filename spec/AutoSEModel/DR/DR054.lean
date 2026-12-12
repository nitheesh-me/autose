/-
DR-054: Forge in the Free Edition, with a Read-Only Design Stage.

Every rule of the DR as a named `Prop` over the stage facts (`AutoSEModel.Dashboard.Facts`,
`AutoSEModel.Pipeline.Facts`), each quoting the sentence it states, and the headline `spec`.

Amended by DR-083: the stage list "Design → Plan → Execute → Validate" (DR-054.c1) is replaced by
"Design → Plan → Execute". The original rule is stated as `forgeWithValidate`, its successor as
`forgeWithoutValidate`, and `superseded_by_DR_083` proves the two cannot both hold. The headline
keeps what DR-054 still decides: forge exists and starts with Design.

Not about code (out of scope in `spec/claims/DR-054.toml`): what stays Pro-only (no Pro code in
this tree), and DR-032's packaging rule.
-/
import AutoSEModel.Dashboard.Facts
import AutoSEModel.Pipeline.Facts
import AutoSEModel.Tools.ReadOnly

namespace AutoSE.DR.DR_054
open AutoSE

/-- "The free edition has the `forge` tier: Design → Plan → Execute → Validate, with a validator
able to loop back to Design." (DR-054.c1, as written.) -/
def forgeWithValidate : Prop :=
  Pipeline.Facts.forgeStages = ["design", "plan", "execute", "validate"]

/-- DR-083.c1, its successor: "`forge` is Design → Plan → Execute." -/
def forgeWithoutValidate : Prop := Pipeline.Facts.forgeStages = ["design", "plan", "execute"]

/-- What DR-054.c1 still decides under DR-083: the free edition has forge, it starts with
Design, and a loopback to Design would still reach Design. -/
def forgeStartsWithDesign : Prop :=
  Pipeline.Facts.tierSpecStages.lookup "forge" = some Pipeline.Facts.forgeStages ∧
  Pipeline.Facts.forgeStages.head? = some "design" ∧
  resolveTarget (some .design) [.design, .plan, .execute] = .design

/-- "The free Design stage is **read-only**.": it has no file-writing tool, and its `run_command`
runs only DR-085's read-only programs (`Tools.ReadOnly.ReadsOnly`), so `echo x > a.py` is
refused. -/
def designReadOnly : Prop :=
  "write_file" ∉ Dashboard.Facts.designTools ∧ "edit_file" ∉ Dashboard.Facts.designTools ∧
  Tools.ReadOnly.ReadsOnly "design"

/-- "The note is the `design_doc` artifact, handed to Plan, Execute and Validate as the approach
already decided. It writes no file, so there is no decision-records directory, no write guard,
and no ADR in the repository." As amended by DR-083 there is no Validate: the note is handed to
every stage after Design, which are Plan and Execute; and Design writes no file
(`designReadOnly`). -/
def noteHandedOn : Prop :=
  Dashboard.Facts.designArtifact = ["design_doc"] ∧
  (Dashboard.Facts.forgeStages.tail.all fun s =>
    (Dashboard.Facts.handed Dashboard.Facts.forgeStages Dashboard.Facts.forgeArtifact s
      (fun _ => true)).contains "design_doc") = true ∧
  Dashboard.Facts.forgeStages.tail = ["plan", "execute"] ∧
  "write_file" ∉ Dashboard.Facts.designTools ∧ Tools.ReadOnly.ReadsOnly "design"

/-- The note's recipients as written: Plan, Execute and Validate (superseded by DR-083). -/
def noteToValidate : Prop := Dashboard.Facts.forgeStages.tail = ["plan", "execute", "validate"]

/-- The recipients as written and DR-083's stage list cannot both hold. -/
theorem note_recipients_superseded : ¬ (noteToValidate ∧ noteHandedOn) := by
  rintro ⟨h1, -, -, h2, -⟩
  rw [h1] at h2; exact absurd h2 (by decide)

/-- "`tuning.forge` and the `prompts.design` override are honoured in the free edition." -/
def forgeConfigHonoured : Prop :=
  "forge" ∈ Dashboard.Facts.tuningSections ∧ "design" ∈ Dashboard.Facts.knownPromptNames

/-- "Classification can answer `forge`, so architecture-level requests get a design pass in
both editions." -/
def classifiedToForge : Prop := ∀ c, stepTier c (.classified (.known .forge)) = .forge

/-- DR-054 decides that the free edition has the forge tier, whose Design stage only reads and
hands a design note on, with its tuning and prompt honoured; as amended by DR-083, forge runs
no Validate. -/
def spec : Prop :=
  forgeStartsWithDesign ∧ forgeWithoutValidate ∧ designReadOnly ∧ noteHandedOn ∧
  forgeConfigHonoured ∧ classifiedToForge

/-- The original stage list and DR-083's cannot both hold. -/
theorem superseded_by_DR_083 : ¬ (forgeWithValidate ∧ forgeWithoutValidate) := by
  rintro ⟨h1, h2⟩
  unfold forgeWithValidate at h1
  unfold forgeWithoutValidate at h2
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem classified_to_forge : classifiedToForge := by
  intro c; cases c <;> rfl

/-- **DR-054.c6.** Classification can raise any session to forge. -/
@[dr_claim "DR-054.c6"]
theorem classified_to_forge_claim : classifiedToForge := classified_to_forge

/-- **DR-054**, the headline, as amended by DR-083. -/
@[dr_claim "DR-054"]
theorem holds : spec :=
  ⟨⟨by decide, by decide, by decide⟩, Pipeline.Facts.no_validate_stage.2.1,
   ⟨Dashboard.Facts.design_read_only.1, Dashboard.Facts.design_read_only.2,
     Tools.ReadOnly.design_stage_writes_nothing⟩,
   ⟨Dashboard.Facts.design_note_handed_on.1, Dashboard.Facts.design_note_handed_on.2.1, by decide,
     Dashboard.Facts.design_note_handed_on.2.2, Tools.ReadOnly.design_stage_writes_nothing⟩,
   Dashboard.Facts.forge_tuning_and_prompt, classified_to_forge⟩

end AutoSE.DR.DR_054
