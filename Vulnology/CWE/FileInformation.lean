import Vulnology.CWE.InformationExposure

/-! File placement, source publication and web-root storage retain their own
contracts. A container permission does not authorize its sensitive contents.
Access capability does not manufacture an actual read. The official 538
maintenance notes warn that its taxonomy may become a category. -/
namespace CWE

structure FileInformation (Run Artifact Information Actor : Type) where
  content : InformationContent Run Artifact Information
  placed : Run → Artifact → Prop
  accessible : Run → Artifact → Actor → Prop
  containerAuthorization : Actor → Artifact → Option Bool
  informationAuthorization : Actor → Information → Option Bool
  obtained : Run → Artifact → Actor → Information → Prop

/-- CWE-538: the same actor is allowed the container, but not the same data. -/
abbrev SensitiveInformationInAccessibleFile
    (m : FileInformation Run Artifact Information Actor) (run : Run) : Prop :=
  ∃ artifact information actor, m.content.SensitiveAt run artifact information ∧
    m.placed run artifact ∧ m.accessible run artifact actor ∧
    m.containerAuthorization actor artifact = some true ∧
    m.informationAuthorization actor information = some false

structure SourceInformation (Run Artifact Information Actor : Type) where
  files : FileInformation Run Artifact Information Actor
  source : Artifact → Prop
  intendedSourceAccess : Actor → Artifact → Option Bool
  providesSource : Run → Artifact → Actor → Prop
  includedSource : Run → Artifact → Prop

/-- CWE-540 requires actual access provision and independent non-public intent. -/
abbrev SensitiveInformationInSource
    (m : SourceInformation Run Artifact Information Actor) (run : Run) : Prop :=
  ∃ artifact information actor, m.files.content.SensitiveAt run artifact information ∧
    m.source artifact ∧ m.intendedSourceAccess actor artifact = some false ∧
    m.providesSource run artifact actor

/-- CWE-541 does not invent an unintended-access/unauthorized-actor premise. -/
abbrev SensitiveInformationInInclude
    (m : SourceInformation Run Artifact Information Actor) (run : Run) : Prop :=
  ∃ artifact information actor, m.files.content.SensitiveAt run artifact information ∧
    m.source artifact ∧ m.includedSource run artifact ∧ m.providesSource run artifact actor

structure WebRootInformation (Run Artifact Information Actor : Type) where
  files : FileInformation Run Artifact Information Actor
  underDocumentRoot : Run → Artifact → Prop
  insufficientAccessControl : Run → Artifact → Information → Prop

/-- CWE-219 says 'might make accessible'; a completed read is not required. -/
abbrev SensitiveFileUnderWebRoot
    (m : WebRootInformation Run Artifact Information Actor) (run : Run) : Prop :=
  ∃ artifact information, m.files.content.SensitiveAt run artifact information ∧
    m.files.placed run artifact ∧ m.underDocumentRoot run artifact ∧
    m.insufficientAccessControl run artifact information

def FileInformation.exposure (m : FileInformation Run Artifact Information Actor) :
    InformationExposure Run Artifact Information Actor where
  content := m.content
  obtainable := m.obtained
  authorization := m.informationAuthorization

theorem accessible_file_with_read_exposes_information
    {m : FileInformation Run Artifact Information Actor} {run}
    (weakness : SensitiveInformationInAccessibleFile m run)
    (read : ∀ artifact information actor,
      m.content.SensitiveAt run artifact information → m.placed run artifact →
      m.accessible run artifact actor → m.obtained run artifact actor information) :
    ExposureOfSensitiveInformation m.exposure run := by
  rcases weakness with ⟨artifact, information, actor, content, placed, accessible, _, unauthorized⟩
  exact ⟨artifact, information, actor, content, read artifact information actor content placed accessible, unauthorized⟩

theorem include_with_private_intent_is_source
    {m : SourceInformation Run Artifact Information Actor} {run}
    (weakness : SensitiveInformationInInclude m run)
    (privateIntent : ∀ actor artifact, m.source artifact →
      m.providesSource run artifact actor → m.intendedSourceAccess actor artifact = some false) :
    SensitiveInformationInSource m run := by
  rcases weakness with ⟨artifact, information, actor, content, source, _, access⟩
  exact ⟨artifact, information, actor, content, source, privateIntent actor artifact source access, access⟩

theorem source_with_placement_and_permissions_is_accessible_file
    {m : SourceInformation Run Artifact Information Actor} {run}
    (weakness : SensitiveInformationInSource m run)
    (placement : ∀ artifact actor, m.source artifact → m.providesSource run artifact actor →
      m.files.placed run artifact ∧ m.files.accessible run artifact actor ∧
      m.files.containerAuthorization actor artifact = some true)
    (unauthorized : ∀ artifact information actor,
      m.files.content.SensitiveAt run artifact information →
      m.providesSource run artifact actor → m.files.informationAuthorization actor information = some false) :
    SensitiveInformationInAccessibleFile m.files run := by
  rcases weakness with ⟨artifact, information, actor, content, source, _, access⟩
  rcases placement artifact actor source access with ⟨placed, accessible, allowed⟩
  exact ⟨artifact, information, actor, content, placed, accessible, allowed,
    unauthorized artifact information actor content access⟩

theorem no_sensitive_file_content_excludes_all
    {m : SourceInformation Run Artifact Information Actor}
    {w : WebRootInformation Run Artifact Information Actor} {run}
    (same : w.files = m.files)
    (clean : ∀ artifact information, ¬ m.files.content.SensitiveAt run artifact information) :
    ¬ SensitiveInformationInAccessibleFile m.files run ∧
    ¬ SensitiveInformationInSource m run ∧ ¬ SensitiveInformationInInclude m run ∧
    ¬ SensitiveFileUnderWebRoot w run := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨a, i, _, content, _⟩; exact clean a i content
  · rintro ⟨a, i, _, content, _⟩; exact clean a i content
  · rintro ⟨a, i, _, content, _⟩; exact clean a i content
  · rintro ⟨a, i, content, _⟩; rw [same] at content; exact clean a i content

end CWE
