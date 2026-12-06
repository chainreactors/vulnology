import VulnologyTests.Assert
import VulnologyExamples.LockProgressExamples
import Vulnology.Mod.LockProgressSafety

namespace VulnologyTests.Rejections.LockProgressExamples__LockProgressSafety

-- lock-progress-circular-safe-overclaim
expect_proof_error
example : (
¬ CWE.Deadlock (CWE.LockProgressInterpretation.progress (CWE.LockProgressRuntime.step .circular) .circular CWE.LockProgressExamples.request) (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)
) :=
CWE.LockProgressSafety.ordered_all_no_833 CWE.LockProgressExamples.zeroCells 91

-- lock-progress-duplicate-lock-safe-overclaim
expect_proof_error
example : (
¬ CWE.MultipleLocks (CWE.LockProgressInterpretation.accounting (CWE.LockProgressRuntime.step .doubleAcquire) CWE.LockProgressExamples.request) (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)
) :=
CWE.LockProgressSafety.ordered_all_no_764 CWE.LockProgressExamples.zeroCells 91

-- lock-progress-duplicate-unlock-safe-overclaim
expect_proof_error
example : (
¬ CWE.MultipleUnlocks (CWE.LockProgressInterpretation.accounting (CWE.LockProgressRuntime.step .doubleRelease) CWE.LockProgressExamples.request) (CWE.LockProgressRuntime.initial CWE.LockProgressExamples.request)
) :=
CWE.LockProgressSafety.ordered_all_no_765 CWE.LockProgressExamples.zeroCells 91

end VulnologyTests.Rejections.LockProgressExamples__LockProgressSafety
