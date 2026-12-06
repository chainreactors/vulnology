import VulnologyTests.Assert
import VulnologyExamples.BusTransactionsExamples

namespace VulnologyTests.Rejections.BusTransactionsExamples

-- bus-transactions-early-data-safe-overclaim
expect_proof_error
example : (
¬ CWE.InsecureControlDataDesynchronization (CWE.BusTransactionsInterpretation.controlModel CWE.BusTransactionsExamples.known CWE.BusTransactionsExamples.earlyObservation) ()
) :=
(CWE.BusTransactionsExamples.data_before_check_is_1264_but_not_1476).2.1

-- bus-transactions-stalled-request-safe-overclaim
expect_proof_error
example : (
¬ CWE.UnboundedSpeculativeWriteRequest (CWE.BusTransactionsInterpretation.requestModel (CWE.BusTransactionsExamples.knownWith CWE.BusTransactionsExamples.stalled) CWE.BusTransactionsExamples.stuckObservation) ()
) :=
(CWE.BusTransactionsExamples.stalled_request_is_1476_but_not_1264).2.2

-- bus-transactions-unknown-data-is-known-absent-overclaim
expect_proof_error
example : (
CWE.BusTransactionsRuntime.evaluate CWE.BusTransactionsRuntime.safe CWE.BusTransactionsExamples.environment (some .pending) none CWE.BusTransactionsExamples.machine CWE.BusTransactionsExamples.request = CWE.BusTransactionsRuntime.evaluate CWE.BusTransactionsRuntime.safe CWE.BusTransactionsExamples.environment (some .pending) (some none) CWE.BusTransactionsExamples.machine CWE.BusTransactionsExamples.request
) :=
by decide

-- bus-transactions-deadline-is-finish-instead-of-release-overclaim
expect_proof_error
example : (
open CWE.BusManagerRuntime CWE.BusTransactionsExamples in timely 105 (forecast (knownWith [.manager (.supply 73), .manager .finish]) 100).releasedAt = true
) :=
by decide

-- bus-transactions-deny-all-preserves-availability-overclaim
expect_proof_error
example : (
(CWE.BusTransactionsRuntime.evaluate CWE.BusTransactionsRuntime.denyAll CWE.BusTransactionsExamples.environment (some .pending) (some none) CWE.BusTransactionsExamples.machine CWE.BusTransactionsExamples.request).1 = CWE.BusTransactionsExamples.successMachine
) :=
by decide

-- bus-transactions-late-denial-erases-cache-overclaim
expect_proof_error
example : (
(CWE.BusTransactionsRuntime.evaluate CWE.BusTransactionsRuntime.early (CWE.BusTransactionsExamples.envWith { CWE.BusTransactionsExamples.contract with continuation := some CWE.BusTransactionsExamples.deniedSteps }) (some .pending) (some none) CWE.BusTransactionsExamples.machine CWE.BusTransactionsExamples.request).1.cache = []
) :=
by decide

-- bus-transactions-1264-implies-1476-overclaim
expect_proof_error
example : (
CWE.UnboundedSpeculativeWriteRequest (CWE.BusTransactionsInterpretation.requestModel CWE.BusTransactionsExamples.known CWE.BusTransactionsExamples.earlyObservation) ()
) :=
by rw [CWE.BusTransactionsInterpretation.request_defect_iff _ _ _ rfl]; decide

-- bus-transactions-1476-implies-1264-overclaim
expect_proof_error
example : (
CWE.InsecureControlDataDesynchronization (CWE.BusTransactionsInterpretation.controlModel (CWE.BusTransactionsExamples.knownWith CWE.BusTransactionsExamples.stalled) CWE.BusTransactionsExamples.stuckObservation) ()
) :=
by rw [CWE.BusTransactionsInterpretation.transfer_defect_iff _ _ _ rfl]; decide

end VulnologyTests.Rejections.BusTransactionsExamples
