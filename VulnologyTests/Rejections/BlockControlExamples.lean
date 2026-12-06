import VulnologyTests.Assert
import VulnologyExamples.BlockControlExamples

namespace VulnologyTests.Rejections.BlockControlExamples

-- block-control-missing-safe-overclaim
expect_proof_error
example : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ IncorrectBlockDelimitation (blockModel missing approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in repaired_no_483

-- block-control-dead-always-overclaim
expect_proof_error
example : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in AlwaysIncorrectControlFlowImplementation (flowModel dead approved)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_is_670

-- block-control-one-run-always-overclaim
expect_proof_error
example : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in AlwaysIncorrectControlFlowImplementation (flowModel .reset identity)
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_is_670

-- block-control-one-statement-overclaim
expect_proof_error
example : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in IncorrectBlockDelimitation (blockModel one single) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in missing_is_483

-- block-control-partial-enclosure-safe-overclaim
expect_proof_error
example : (
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in ¬ IncorrectBlockDelimitation (blockModel partialBlock approved) ()
) :=
open CWE CWE.BlockControlProtocol CWE.BlockControlExamples in repaired_no_483

end VulnologyTests.Rejections.BlockControlExamples
