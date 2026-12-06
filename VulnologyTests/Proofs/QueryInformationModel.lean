import Vulnology.CWE.QueryInformationModel

namespace VulnologyTests.Proofs.QueryInformationModel

theorem case_612_to_1230_indexed_artifact_preserves_original_binding : (
open CWE in ∀ {O D F I A : Type} (m : SensitiveSearchIndex O D F I A) o,
  ImproperAuthorizationOfSensitiveIndex m o → SensitiveInformationThroughMetadata m.derived o
) :=
fun m o ⟨document, artifact, info, actor, content, _, derived, restricted, available⟩ => ⟨document, artifact, info, actor, content, derived, restricted, available⟩

theorem case_202_to_1230_inferred_fact_from_the_protected_original : (
open CWE in ∀ {O D F I A : Type} (q : QueryInference O F I A)
    (m : DerivedInformation O D F I A) (o : O),
  q.content = m.content →
  (∀ evidence actor info, q.legitimateStatistics o evidence actor → q.priorUncertain evidence info →
    q.posteriorKnows evidence info → ∃ doc, m.derivedFrom o doc evidence info ∧ m.originalProtected doc actor) →
  (∀ evidence actor info, q.observed o evidence actor → q.posteriorKnows evidence info →
    m.available o evidence actor info) →
  SensitiveInformationThroughDataQueries q o → SensitiveInformationThroughMetadata m o
) :=
by
  intro O D F I A q m o same provenance shared
  rintro ⟨artifact, info, actor, content, saw, statistic, uncertain, learned⟩
  obtain ⟨original, derived, restricted⟩ := provenance artifact actor info statistic uncertain learned
  rw [same] at content
  exact ⟨original, artifact, info, actor, content, derived, restricted, shared artifact actor info saw learned⟩

end VulnologyTests.Proofs.QueryInformationModel
