import VulnologyTests.Assert
import Vulnology.CWE.UncheckedNull

namespace VulnologyTests.Rejections.UncheckedNull

-- null-pointer-checked-caller-dereferences-null-overclaim
expect_proof_error
example : (
(CWE.NullPointerProtocol.run CWE.NullPointerProtocol.checked CWE.NullPointerExamples.environment CWE.NullPointerProtocol.initial (.lookup 9) .scalar).2 = .read CWE.NullPointerExamples.failedRead
) :=
by rfl

-- null-pointer-guard-refusal-is-dereference-overclaim
expect_proof_error
example : (
(CWE.NullPointerProtocol.read CWE.NullPointerExamples.environment CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).2 = .read CWE.NullPointerExamples.failedRead
) :=
by rfl

-- null-pointer-leaf-conjunction-is-chain-overclaim
expect_proof_error
example : (
CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.unrelatedContext.chainModel CWE.NullPointerExamples.failedCall CWE.NullPointerExamples.secondRead
) :=
CWE.NullPointerExamples.same_unchecked_failure_return_forms_complete_chain

-- null-pointer-performed-wrong-check-is-missing-check-overclaim
expect_proof_error
example : (
CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.wrongContext.chainModel CWE.NullPointerExamples.failedCall CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.same_unchecked_failure_return_forms_complete_chain

-- null-pointer-ignored-correct-check-is-missing-check-overclaim
expect_proof_error
example : (
CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.ignoredContext.chainModel CWE.NullPointerExamples.failedCall CWE.NullPointerExamples.wrongRead
) :=
CWE.NullPointerExamples.same_unchecked_failure_return_forms_complete_chain

-- null-pointer-legitimate-null-is-failure-chain-overclaim
expect_proof_error
example : (
CWE.UncheckedNullReturnDereference CWE.NullPointerExamples.pureContext.chainModel CWE.NullPointerExamples.pureCall CWE.NullPointerExamples.failedRead
) :=
CWE.NullPointerExamples.same_unchecked_failure_return_forms_complete_chain

-- null-pointer-no-return-is-null-overclaim
expect_proof_error
example : (
CWE.NullPointerExamples.noReturnCall.value = some .null
) :=
by rfl

-- null-pointer-unknown-pointer-is-known-null-overclaim
expect_proof_error
example : (
CWE.NullPointerProtocol.observePointer none [] = (.ok .null, [])
) :=
by rfl

-- null-pointer-unknown-null-behavior-is-fault-overclaim
expect_proof_error
example : (
(CWE.NullPointerProtocol.uncheckedRead { CWE.NullPointerExamples.environment with nullBehavior := none } CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).2 = .read CWE.NullPointerExamples.failedRead
) :=
by rfl

-- null-pointer-valid-read-is-null-dereference-overclaim
expect_proof_error
example : (
CWE.NullPointerDereference CWE.NullPointerExamples.validContext.model CWE.NullPointerExamples.validRead
) :=
CWE.NullPointerExamples.real_failed_return_reaches_actual_null_dereference

-- null-pointer-undefined-has-known-old-heap-overclaim
expect_proof_error
example : (
(CWE.NullPointerProtocol.uncheckedRead CWE.NullPointerExamples.undefinedEnvironment CWE.NullPointerExamples.failedState CWE.NullPointerExamples.failedRequest).1.heap = some CWE.TypedResourceProtocol.initial
) :=
by rfl

-- null-pointer-released-pointer-is-null-overclaim
expect_proof_error
example : (
(CWE.NullPointerProtocol.uncheckedRead CWE.NullPointerExamples.validEnvironment CWE.NullPointerExamples.releasedState ⟨.literal (some (.pointer CWE.NullPointerExamples.pointer)), .scalar⟩).2 = .read CWE.NullPointerExamples.failedRead
) :=
by rfl

end VulnologyTests.Rejections.UncheckedNull
