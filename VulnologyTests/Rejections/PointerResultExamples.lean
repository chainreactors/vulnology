import VulnologyTests.Assert
import VulnologyExamples.PointerResultExamples

namespace VulnologyTests.Rejections.PointerResultExamples

-- pointer-result-unchecked-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ¬ PointerReturnOutsideExpectedRange (model .uncheckedIndex environment request) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in checked_no_466 _ _

-- pointer-result-foreign-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in ¬ PointerReturnOutsideExpectedRange (model (.fixed ⟨2, 5⟩) environment ⟨13, none⟩) ()
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in checked_no_466 _ _

-- pointer-result-null-is-pointer-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .null (some environment) request = .pointer ⟨1, 0⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in by rfl

-- pointer-result-integer-is-pointer-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run (.constant 8) (some environment) request = .pointer ⟨1, 8⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in by rfl

-- pointer-result-position-only-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in Expected environment.expected ⟨2, 5⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in by decide

-- pointer-result-end-always-safe-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked (some environment) request = .pointer ⟨1, 8⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in by rfl

-- pointer-result-missing-index-zero-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked (some environment) ⟨17, none⟩ = .pointer ⟨1, 4⟩
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in by rfl

-- pointer-result-unknown-default-overclaim
expect_proof_error
example : (
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in run .checked none request = .null
) :=
open CWE CWE.PointerResultProtocol CWE.PointerResultExamples in by rfl

end VulnologyTests.Rejections.PointerResultExamples
