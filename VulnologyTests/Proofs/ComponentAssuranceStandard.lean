import Vulnology.CWE.ComponentAssuranceStandard

namespace VulnologyTests.Proofs.ComponentAssuranceStandard

theorem case_1357_assurance_as_development_rule : (
open CWE CWE.ComponentTrust in ∀ (m : CodingStandards.Model Review Aspect Error), m.assessment.artifact.check = .ok m.assessment.artifact → assuranceRule ∈ m.assessment.approved → m.isDevelopmentRule assuranceRule → m.assessment.artifact.meaning → ImproperAdherenceToCodingStandards m
) :=
CWE.ComponentTrust.inadequate_assurance_implies_710

theorem case_1357_without_development_rule : (
open CWE CWE.ComponentTrust in ∃ r : Review, r.meaning ∧ ¬ ImproperAdherenceToCodingStandards (CodingStandards.ofDevelopmentRules ⟨r, .sourceCode, ([] : List (Conventions.Rule Review Aspect Error))⟩)
) :=
CWE.ComponentTrust.inadequate_without_development_rule

end VulnologyTests.Proofs.ComponentAssuranceStandard
