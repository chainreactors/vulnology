import VulnologyTests.Assert
import VulnologyExamples.PointerAssignmentExamples

namespace VulnologyTests.Rejections.PointerAssignmentExamples

-- pointer-assignment-literal-safety-overclaim
expect_proof_error
example : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in ¬ FixedNonNullPointerAssignment (model (.literal 4096) none state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in literal_null_no_587 _ _ _

-- pointer-assignment-null-defect-overclaim
expect_proof_error
example : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in FixedNonNullPointerAssignment (model (.literal 0) none state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in actual_nonnull_literal _ _ _ _ (by decide)

-- pointer-assignment-dynamic-defect-overclaim
expect_proof_error
example : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in FixedNonNullPointerAssignment (model .resolve (some environment) state request) ()
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in actual_nonnull_literal (some environment) state request 4096 (by decide)

-- pointer-assignment-unknown-zero-overclaim
expect_proof_error
example : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in (apply .resolve none state request).2 = .assigned 0
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in by rfl

-- pointer-assignment-returned-is-store-overclaim
expect_proof_error
example : (
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in (apply (.constant 4096) none state request).2 = .assigned 4096
) :=
open CWE CWE.PointerAssignmentProtocol CWE.PointerAssignmentExamples in by rfl

end VulnologyTests.Rejections.PointerAssignmentExamples
