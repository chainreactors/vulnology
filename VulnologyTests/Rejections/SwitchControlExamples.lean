import VulnologyTests.Assert
import VulnologyExamples.SwitchControlExamples

namespace VulnologyTests.Rejections.SwitchControlExamples

-- switch-control-known-current-branch-safe-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ OmittedBreakInSwitch (switchModel approved missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in repaired_no_484

-- switch-control-intentional-is-omitted-break-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in OmittedBreakInSwitch (switchModel intentional missingBreak) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_break_is_484

-- switch-control-return-is-fallthrough-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in OmittedBreakInSwitch (switchModel approved returning) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_break_is_484

-- switch-control-shared-labels-is-multiple-code-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in OmittedBreakInSwitch (switchModel approved grouped) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_break_is_484

-- switch-control-dead-source-not-missing-default-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ¬ MissingDefaultCase (staticModel deadDefault) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in repaired_no_478

-- switch-control-single-case-is-multiple-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in MissingDefaultCase (staticModel oneCase) ()
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in missing_default_is_478

-- switch-control-reference-empty-break-cannot-skip-stop
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, reference approved (emptyStopBranches .breakSwitch) 0 before = before + 1
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by intro before; rfl

-- switch-control-reference-empty-return-cannot-skip-stop
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, reference approved (emptyStopBranches .returnSwitch) 0 before = before + 1
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by intro before; rfl

-- switch-control-reference-grouped-label-not-empty-reference
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in ∀ before, reference approved groupedBranches 0 before = before
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in by intro before; rfl

-- switch-control-reference-grouped-label-670-overclaim
expect_proof_error
example : (
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in AlwaysIncorrectControlFlowImplementation (flowModel approved grouped)
) :=
open CWE CWE.SwitchControlProtocol CWE.SwitchControlExamples in grouped_labels_no_670

end VulnologyTests.Rejections.SwitchControlExamples
