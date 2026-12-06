import VulnologyTests.Assert
import VulnologyExamples.ArgumentOrderExamples

namespace VulnologyTests.Rejections.ArgumentOrderExamples

-- 683-reject-swapped-as-permitted
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ArgumentOrderProtocol.orderAllowed ⟨[{ numericSlot with role := some .source }, { numericSlot with role := some .destination }], [], none⟩ [destination, source] = true
) :=
by rfl

-- 683-reject-normal-as-wrong
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ArgumentOrderProtocol.orderAllowed ⟨[sourceSlot, destinationSlot], [], none⟩ [source, destination] = false
) :=
by rfl

-- 683-reject-missing-as-wrong-order
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ArgumentOrderProtocol.orderAllowed ⟨[sourceSlot, destinationSlot], [], none⟩ [source] = false
) :=
by rfl

-- 683-reject-value-as-wrong-order
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ArgumentOrderProtocol.orderAllowed ⟨[sourceSlot, destinationSlot], [], none⟩ [changed, destination] = false
) :=
by rfl

-- 683-reject-equal-values-as-permitted
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in ArgumentOrderProtocol.orderAllowed ⟨[{ numericSlot with role := some .source }, { numericSlot with role := some .destination }], [], none⟩ [{ destination with value := .number 3 }, source] = true
) :=
by rfl

-- 683-reject-missing-signature-as-call
expect_proof_error
example : (
open CWE CWE.FunctionArgumentsProtocol CWE.FunctionArgumentsExamples in evaluate approvedRegistry (.invoke .unknown normalExpressions) ordinary = .called ⟨.unknown, []⟩
) :=
by rfl

end VulnologyTests.Rejections.ArgumentOrderExamples
