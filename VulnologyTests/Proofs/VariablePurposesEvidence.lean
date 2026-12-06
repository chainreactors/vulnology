import Vulnology.CWE.VariablePurposesEvidence

namespace VulnologyTests.Proofs.VariablePurposesEvidence

theorem case_1109_compatible_evidence : (
open CWE in ∀ (e : VariablePurposes.Assessment Nat Nat Nat Nat Nat) (m : VariablePurposes Nat Nat Nat Nat), e.Compatible m → (e.known.check = true ↔ UseOfSameVariableForMultiplePurposes m e.known.element e.known.binding)
) :=
open CWE in VariablePurposes.Assessment.sound

theorem case_1109_all_completions_safe : (
open CWE in ∀ e : VariablePurposes.Assessment Nat Nat Nat Nat Nat, ¬ e.meaning ↔ ∀ m, e.Compatible m → ¬ UseOfSameVariableForMultiplePurposes m e.known.element e.known.binding
) :=
open CWE in VariablePurposes.Assessment.no_violation_iff

end VulnologyTests.Proofs.VariablePurposesEvidence
