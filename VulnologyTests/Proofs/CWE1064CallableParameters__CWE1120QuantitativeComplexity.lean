import Vulnology.CWE.CWE1064CallableParameters
import Vulnology.CWE.CWE1120QuantitativeComplexity

namespace VulnologyTests.Proofs.CWE1064CallableParameters__CWE1120QuantitativeComplexity

theorem case_1064_to_1120_measure : (
open CWE in ∀ (a n : Nat), ExcessiveCodeComplexity (CodeComplexity.checkedCount (fun _ : Nat => true) (id)) (fun actual limit => limit < actual) a n ↔ InvokableControlElementWithExcessiveParameters a n
) :=
open CWE in fun a n => by
  rw [CodeComplexity.exceeds_count_iff]
  simp [InvokableControlElementWithExcessiveParameters]

end VulnologyTests.Proofs.CWE1064CallableParameters__CWE1120QuantitativeComplexity
