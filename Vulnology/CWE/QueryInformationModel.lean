import Vulnology.CWE.InformationExposure

namespace CWE

/-- Legitimate statistical observations distinguish previously possible protected
facts. Prior uncertainty and posterior knowledge are separate, actual premises. -/
structure QueryInference (Occurrence Evidence Information Actor : Type) where
  content : InformationContent Occurrence Evidence Information
  observed : Occurrence → Evidence → Actor → Prop
  legitimateStatistics : Occurrence → Evidence → Actor → Prop
  priorUncertain : Evidence → Information → Prop
  posteriorKnows : Evidence → Information → Prop

def SensitiveInformationThroughDataQueries
    (m : QueryInference Occurrence Evidence Information Actor) (occurrence : Occurrence) : Prop :=
  ∃ evidence information actor, m.content.SensitiveAt occurrence evidence information ∧
    m.observed occurrence evidence actor ∧ m.legitimateStatistics occurrence evidence actor ∧
    m.priorUncertain evidence information ∧ m.posteriorKnows evidence information

/-- Original protection, actual derivation, derived access and sensitive content
are independent. Derivation may preserve content or support a justified inference. -/
structure DerivedInformation (Occurrence Resource Artifact Information Actor : Type) where
  content : InformationContent Occurrence Artifact Information
  derivedFrom : Occurrence → Resource → Artifact → Information → Prop
  originalProtected : Resource → Actor → Prop
  available : Occurrence → Artifact → Actor → Information → Prop

def SensitiveInformationThroughMetadata
    (m : DerivedInformation Occurrence Resource Artifact Information Actor) (occurrence : Occurrence) : Prop :=
  ∃ resource artifact information actor, m.content.SensitiveAt occurrence artifact information ∧
    m.derivedFrom occurrence resource artifact information ∧ m.originalProtected resource actor ∧
    m.available occurrence artifact actor information

/-- A real index of the same original document exposes indexed portions to an
actor lacking original access. Search permission alone is not original permission. -/
structure SensitiveSearchIndex (Occurrence Document Artifact Information Actor : Type) where
  derived : DerivedInformation Occurrence Document Artifact Information Actor
  indexed : Occurrence → Document → Artifact → Prop

def ImproperAuthorizationOfSensitiveIndex
    (m : SensitiveSearchIndex Occurrence Document Artifact Information Actor) (occurrence : Occurrence) : Prop :=
  ∃ document artifact information actor, m.derived.content.SensitiveAt occurrence artifact information ∧
    m.indexed occurrence document artifact ∧ m.derived.derivedFrom occurrence document artifact information ∧
    m.derived.originalProtected document actor ∧ m.derived.available occurrence artifact actor information

theorem prior_known_excludes_202 {m : QueryInference Occurrence Evidence Information Actor} {occurrence}
    (known : ∀ evidence information, ¬ m.priorUncertain evidence information) :
    ¬ SensitiveInformationThroughDataQueries m occurrence := by
  rintro ⟨evidence,information,_,_,_,_,uncertain,_⟩
  exact known evidence information uncertain

theorem protected_derived_access_excludes_1230
    {m : DerivedInformation Occurrence Resource Artifact Information Actor} {occurrence}
    (blocked : ∀ artifact actor information, ¬ m.available occurrence artifact actor information) :
    ¬ SensitiveInformationThroughMetadata m occurrence := by
  rintro ⟨_,artifact,information,actor,_,_,_,observed⟩
  exact blocked artifact actor information observed

end CWE
