import Vulnology.CWE.InformationExposure

namespace CWE

/-- A sent artifact contains the actual data transmitted to the same recipient.
Transmission is separate from storage, resource sharing and a recipient read. -/
structure SentInformation (Occurrence Artifact Information Actor : Type) where
  content : InformationContent Occurrence Artifact Information
  transmitted : Occurrence → Artifact → Actor → Prop
  authorization : Actor → Information → Option Bool

def SensitiveInformationInSentData
    (m : SentInformation Occurrence Artifact Information Actor) (occurrence : Occurrence) : Prop :=
  ∃ artifact information actor, m.content.SensitiveAt occurrence artifact information ∧
    m.transmitted occurrence artifact actor ∧ m.authorization actor information = some false

/-- Active resources intentionally stored or shared are distinct from resources
released for reuse. Original and remaining content name the same information. -/
structure InformationRemoval (Occurrence Resource Artifact Information Target Actor : Type) where
  content : InformationContent Occurrence Artifact Information
  originalContains : Occurrence → Resource → Information → Prop
  preparedFrom : Occurrence → Resource → Artifact → Prop
  activeIntentionalSharing : Occurrence → Resource → Target → Prop
  available : Occurrence → Artifact → Target → Actor → Information → Prop
  authorization : Actor → Information → Option Bool

def ImproperRemovalBeforeStorageOrTransfer
    (m : InformationRemoval Occurrence Resource Artifact Information Target Actor)
    (occurrence : Occurrence) : Prop :=
  ∃ resource artifact information target actor,
    m.content.SensitiveAt occurrence artifact information ∧
    m.originalContains occurrence resource information ∧ m.preparedFrom occurrence resource artifact ∧
    m.activeIntentionalSharing occurrence resource target ∧
    m.available occurrence artifact target actor information ∧ m.authorization actor information = some false

/-- Developer intent and the other stakeholder's sensitivity policy are separate
host references. Availability is sufficient; a completed read is not required.
The generic description does not invent a per-actor stakeholder denial premise. -/
structure PolicyInformationExposure (Occurrence Artifact Information Actor : Type) where
  content : InformationContent Occurrence Artifact Information
  intendedFunctionality : Occurrence → Artifact → Actor → Information → Prop
  developerAuthorization : Actor → Information → Option Bool
  available : Occurrence → Artifact → Actor → Information → Prop

def ExposureDueToIncompatiblePolicies
    (m : PolicyInformationExposure Occurrence Artifact Information Actor) (occurrence : Occurrence) : Prop :=
  ∃ artifact information actor, m.content.SensitiveAt occurrence artifact information ∧
    m.intendedFunctionality occurrence artifact actor information ∧
    m.developerAuthorization actor information = some true ∧ m.available occurrence artifact actor information

theorem no_sensitive_transfer_content_excludes_212
    {m : InformationRemoval Occurrence Resource Artifact Information Target Actor} {occurrence}
    (clean : ∀ artifact information, ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ ImproperRemovalBeforeStorageOrTransfer m occurrence := by
  rintro ⟨_,artifact,information,_,_,content,_⟩
  exact clean artifact information content

theorem no_sensitive_sent_content_excludes_201
    {m : SentInformation Occurrence Artifact Information Actor} {occurrence}
    (clean : ∀ artifact information, ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ SensitiveInformationInSentData m occurrence := by
  rintro ⟨artifact,information,_,content,_⟩
  exact clean artifact information content

theorem no_sensitive_policy_content_excludes_213
    {m : PolicyInformationExposure Occurrence Artifact Information Actor} {occurrence}
    (clean : ∀ artifact information, ¬ m.content.SensitiveAt occurrence artifact information) :
    ¬ ExposureDueToIncompatiblePolicies m occurrence := by
  rintro ⟨artifact,information,_,content,_⟩
  exact clean artifact information content

end CWE
