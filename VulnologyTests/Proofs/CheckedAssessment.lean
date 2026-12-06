import Vulnology.Theories.CheckedAssessment

namespace VulnologyTests.Proofs.CheckedAssessment

theorem checked_assessment_general_positive : (
∀ (inspection : Except String Nat) (check : Nat → Bool) (meaning : Nat → Prop), (∀ evidence, check evidence = true ↔ meaning evidence) → (inspection.map check = .ok true ↔ ∃ evidence, inspection = .ok evidence ∧ meaning evidence)
) :=
CheckedAssessment.positive_iff

theorem checked_assessment_general_negative : (
∀ (inspection : Except String Nat) (check : Nat → Bool) (meaning : Nat → Prop), (∀ evidence, check evidence = true ↔ meaning evidence) → (inspection.map check = .ok false ↔ ∃ evidence, inspection = .ok evidence ∧ ¬ meaning evidence)
) :=
CheckedAssessment.negative_iff

theorem checked_assessment_general_error : (
∀ (inspection : Except String Nat) (check : Nat → Bool) (reason : String), inspection.map check = .error reason ↔ inspection = .error reason
) :=
CheckedAssessment.error_iff

end VulnologyTests.Proofs.CheckedAssessment
