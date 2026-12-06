import VulnologyTests.Assert
import VulnologyExamples.IntegerShiftExamples

namespace VulnologyTests.Rejections.IntegerShiftExamples

-- integer-shift-unchecked-safe-overclaim
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model unchecked negative) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact repaired_excludes negative

-- integer-shift-inclusive-width-safe-overclaim
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model allowWidth equalWidth) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact repaired_excludes equalWidth

-- integer-shift-upper-only-safe-overclaim
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ¬ IncorrectBitwiseShiftOfInteger (model maximumOnly negative) ()
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact repaired_excludes negative

-- integer-shift-undefined-zero-overclaim
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in ∃ execution, unchecked negative = .executed execution ∧ execution.outcome = .value 0
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨_, rfl, rfl⟩

-- integer-shift-unknown-cannot-model
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in True
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by let invalid := model (fun request => interpretObserved request none) request; trivial

-- integer-shift-unknown-outcome-cannot-model
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in True
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by let invalid := model (fun request => interpretObserved request (some { observed with outcome := none })) request; trivial

-- integer-shift-wrong-request-result
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in Nonempty (Result request)
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨repaired { request with occurrence := request.occurrence + 1 }⟩

-- integer-shift-wrong-width-result
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in Nonempty (Result request)
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨repaired { request with width := request.width + 1 }⟩

-- integer-shift-wrong-amount-result
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in Nonempty (Result request)
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨repaired { request with amount := request.amount + 1 }⟩

-- integer-shift-wrong-operand-result
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in Nonempty (Result request)
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by exact ⟨repaired { request with operand := request.operand + 1 }⟩

-- integer-shift-negative-cannot-evaluate-default
expect_proof_error
example : (
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in True
) :=
open CWE CWE.IntegerShiftProtocol CWE.IntegerShiftExamples in by let invalid := definedValue negative (by decide); trivial

end VulnologyTests.Rejections.IntegerShiftExamples
