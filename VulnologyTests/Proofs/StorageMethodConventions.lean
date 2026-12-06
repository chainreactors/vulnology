import Vulnology.CWE.StorageMethodConventions

namespace VulnologyTests.Proofs.StorageMethodConventions

theorem case_1066_approved_development_rule : (
open CWE CWE.StorageMethods in ∀ (m : CodingStandards.Model Evidence Nat Empty), Rule.serialization.standard ∈ m.assessment.approved → m.isDevelopmentRule Rule.serialization.standard → Rule.serialization.meaning m.assessment.artifact → ImproperAdherenceToCodingStandards m
) :=
CWE.StorageMethods.serialization_implies_710

theorem case_1097_approved_convention : (
open CWE CWE.StorageMethods in ∀ (a : Conventions.Assessment Evidence Nat Empty), Rule.comparison.standard ∈ a.approved → Rule.comparison.meaning a.artifact → InsufficientAdherenceToConventions a
) :=
CWE.StorageMethods.comparison_implies_1076

theorem storage_controls_without_convention : (
open CWE CWE.StorageMethods in ∃ e : Evidence, Rule.serialization.meaning e ∧ Rule.comparison.meaning e ∧ ¬ InsufficientAdherenceToConventions ⟨e, .sourceCode, ([] : List (Conventions.Rule Evidence Nat Empty))⟩ ∧ ¬ ImproperAdherenceToCodingStandards (CodingStandards.ofDevelopmentRules ⟨e, .sourceCode, ([] : List (Conventions.Rule Evidence Nat Empty))⟩)
) :=
CWE.StorageMethods.unapproved_storage_operations

end VulnologyTests.Proofs.StorageMethodConventions
