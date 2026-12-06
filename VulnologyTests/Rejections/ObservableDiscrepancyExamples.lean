import VulnologyTests.Assert
import VulnologyExamples.ObservableDiscrepancyExamples

namespace VulnologyTests.Rejections.ObservableDiscrepancyExamples

-- observable-discrepancy-real-tick-difference-is-zero-overclaim
expect_proof_error
example : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in accountCompleted.left.tick = accountCompleted.right.tick
) :=
by rfl

-- observable-discrepancy-known-absence-is-unknown-overclaim
expect_proof_error
example : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in lookupAccount 1 [] = .error .ambiguousAccount
) :=
by rfl

-- observable-discrepancy-blocked-response-is-observable-overclaim
expect_proof_error
example : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in observe {accountPrepared with policy := {policy with responseAccess := false}} accountCompleted .response 7 .primary = some (view .response accountCompleted.left)
) :=
by rfl

-- observable-discrepancy-unknown-actor-uses-default-overclaim
expect_proof_error
example : (
open CWE CWE.ObservableDiscrepancyRuntime CWE.ObservableDiscrepancyExamples in evaluate vulnerableCatalog {accountRequest with actor := none} = .done accountPrepared accountCompleted
) :=
by rfl

end VulnologyTests.Rejections.ObservableDiscrepancyExamples
