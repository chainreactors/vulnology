import VulnologyTests.Assert
import VulnologyExamples.ExpressionPrecedenceExamples

namespace VulnologyTests.Rejections.ExpressionPrecedenceExamples

-- expression-precedence-coincidence-safe-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ¬ OperatorPrecedenceLogicError (model approvedParser approved mistaken coincidental coincidentalEvent rfl) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by exact repaired_no_783 _ _ rfl

-- expression-precedence-algebraic-difference-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ChangesLogic sums sumLeft sumRight
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by exact ⟨⟨1,1,2⟩,rfl,by decide⟩

-- expression-precedence-parser-default-grouping-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in approvedParser flatTokens = .ok ⟨intended,false⟩
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by rfl

-- expression-precedence-constant-event-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∃ event, evaluate approvedParser approved (.constant 1) differing = .computed event
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by exact ⟨differingEvent,rfl⟩

-- expression-precedence-text-event-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in ∃ event, evaluate approvedParser approved (.text flatTokens) differing = .computed event
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by exact ⟨differingEvent,rfl⟩

-- expression-precedence-operator-substitution-precedence-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in OperatorPrecedenceLogicError (model approvedParser changedOperators mistaken differing differingEvent rfl) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by exact mistaken_is_783 _ _ rfl

-- expression-precedence-operand-substitution-precedence-overclaim
expect_proof_error
example : (
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in OperatorPrecedenceLogicError (model approvedParser changedOperands mistaken differing differingEvent rfl) ()
) :=
open CWE CWE.ExpressionPrecedenceProtocol CWE.ExpressionPrecedenceExamples in by exact mistaken_is_783 _ _ rfl

end VulnologyTests.Rejections.ExpressionPrecedenceExamples
