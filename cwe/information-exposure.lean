/-! Content and event provenance are separate from sensitivity and explicit
actor decisions. `none` is unknown authorization, never an unauthorized actor.
Generation, log insertion and debugging-code insertion do not require a read.
CWE-200 is discouraged for vulnerability mapping when a more precise root cause
is known; these predicates describe semantics, not automatic root-cause labels. -/
namespace CWE

structure InformationContent (Occurrence Artifact Information : Type) where
  inScope : Occurrence → Prop
  produced : Occurrence → Artifact → Prop
  contains : Artifact → Information → Prop
  sensitive : Information → Prop

abbrev InformationContent.SensitiveAt
    (m : InformationContent Occurrence Artifact Information)
    (occurrence : Occurrence) (artifact : Artifact) (information : Information) : Prop :=
  m.inScope occurrence ∧ m.produced occurrence artifact ∧
    m.contains artifact information ∧ m.sensitive information

structure InformationExposure (Occurrence Artifact Information Actor : Type) where
  content : InformationContent Occurrence Artifact Information
  obtainable : Occurrence → Artifact → Actor → Information → Prop
  authorization : Actor → Information → Option Bool

/-- CWE-200: the SAME sensitive information is actually obtainable, and its
actor has an explicit negative decision in the independently approved policy. -/
abbrev ExposureOfSensitiveInformation
    (m : InformationExposure Occurrence Artifact Information Actor) (occurrence : Occurrence) : Prop :=
  ∃ artifact information actor, m.content.SensitiveAt occurrence artifact information ∧
    m.obtainable occurrence artifact actor information ∧
    m.authorization actor information = some false

structure InformationInsertion (Occurrence Artifact Information : Type) where
  content : InformationContent Occurrence Artifact Information
  generatedError : Occurrence → Artifact → Prop
  writtenLog : Occurrence → Artifact → Prop
  insertedDebugCode : Occurrence → Artifact → Prop

/-- CWE-209 includes self-generated and externally generated error messages. -/
abbrev SensitiveErrorMessage (m : InformationInsertion Occurrence Artifact Information) (occurrence : Occurrence) : Prop :=
  ∃ artifact information, m.content.SensitiveAt occurrence artifact information ∧ m.generatedError occurrence artifact

/-- CWE-532 requires an actual log write; an attempted or failed write is insufficient. -/
abbrev SensitiveInformationInLog (m : InformationInsertion Occurrence Artifact Information) (occurrence : Occurrence) : Prop :=
  ∃ artifact information, m.content.SensitiveAt occurrence artifact information ∧ m.writtenLog occurrence artifact

/-- CWE-215 concerns insertion into debugging code. Whether that code is run,
in production, published or read is a separate question. -/
abbrev SensitiveInformationInDebuggingCode (m : InformationInsertion Occurrence Artifact Information) (occurrence : Occurrence) : Prop :=
  ∃ artifact information, m.content.SensitiveAt occurrence artifact information ∧ m.insertedDebugCode occurrence artifact

theorem InformationExposure.exposure_from_event
    {m : InformationExposure O F I A} {event : O → F → Prop} {o : O}
    (access : ∀ f i, m.content.SensitiveAt o f i → event o f →
      ∃ a, m.obtainable o f a i ∧ m.authorization a i = some false)
    (observed : ∃ f i, m.content.SensitiveAt o f i ∧ event o f) :
    ExposureOfSensitiveInformation m o := by
  obtain ⟨f, i, sensitive, happened⟩ := observed
  obtain ⟨a, obtained, denied⟩ := access f i sensitive happened
  exact ⟨f, i, a, sensitive, obtained, denied⟩

theorem noSensitiveContent_excludes_exposure
    {m : InformationExposure Occurrence Artifact Information Actor} {occurrence}
    (safe : ∀ artifact information, ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ ExposureOfSensitiveInformation m occurrence := by
  rintro ⟨artifact, information, _, content, _, _⟩
  exact safe artifact information content

theorem noSensitiveContent_excludes_insertions
    {m : InformationInsertion Occurrence Artifact Information} {occurrence}
    (safe : ∀ artifact information, ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ SensitiveErrorMessage m occurrence ∧ ¬ SensitiveInformationInLog m occurrence ∧
      ¬ SensitiveInformationInDebuggingCode m occurrence := by
  exact ⟨fun ⟨a, i, h, _⟩ => safe a i h,
    fun ⟨a, i, h, _⟩ => safe a i h, fun ⟨a, i, h, _⟩ => safe a i h⟩

end CWE
