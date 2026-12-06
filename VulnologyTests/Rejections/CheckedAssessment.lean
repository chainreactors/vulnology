import VulnologyTests.Assert
import Vulnology.Theories.CheckedAssessment

namespace VulnologyTests.Rejections.CheckedAssessment

-- checked-assessment-reject-error-as-safe
expect_proof_error
example : (
(Except.error "missing source" : Except String Nat).map (fun _ => false) = .ok false
) :=
by rfl

-- checked-assessment-reject-error-as-witness
expect_proof_error
example : (
(Except.error "missing source" : Except String Nat).map (fun _ => true) = .ok true
) :=
by rfl

-- checked-assessment-reject-replaced-error
expect_proof_error
example : (
(Except.error "missing source" : Except String Nat).map (fun _ => false) = .error "unknown policy"
) :=
by rfl

end VulnologyTests.Rejections.CheckedAssessment
