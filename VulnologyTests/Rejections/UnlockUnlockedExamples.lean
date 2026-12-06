import VulnologyTests.Assert
import VulnologyExamples.UnlockUnlockedExamples

namespace VulnologyTests.Rejections.UnlockUnlockedExamples

-- unlock-unlocked-reject-other-owner-is-not-free
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in knownUnlocked otherHolds .primary
) :=
by decide

-- unlock-unlocked-reject-unknown-first-owner-is-not-known-free
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in interpretOwnership request singleStart .primary (some ⟨some .primary,none,some none⟩) = .ok true
) :=
by rfl

-- unlock-unlocked-reject-disabled-command-is-not-an-invocation
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in ((step .doubleRelease disabled .first singleStart).2.trace.getLast?.map Record.invoked) = some true
) :=
by rfl

-- unlock-unlocked-reject-empty-input-does-not-invoke-release
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in (initial request).first.releases.primary = 1
) :=
by rfl

-- unlock-unlocked-reject-pool-observation-is-not-mutex-free
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in interpretOwnership poolRequest singleStart .primary (some (observedOwnership singleStart .primary)) = .ok true
) :=
by rfl

-- unlock-unlocked-reject-rejected-attempt-is-not-success
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in (step .doubleRelease request .first (beforeDuplicate request)).1 = .advanced
) :=
by rfl

-- unlock-unlocked-reject-another-owner-cannot-be-erased
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in interpretOwnership request otherHolds .primary (some ⟨some .primary,some none,some none⟩) = .ok true
) :=
by rfl

-- unlock-unlocked-reject-ordered-cannot-borrow-duplicate-witness
expect_proof_error
example : (
open CWE CWE.LockProgressRuntime CWE.UnlockUnlocked CWE.UnlockUnlockedExamples in UnlockOfUnlockedResource (interpretation step .ordered request) (initial request)
) :=
CWE.UnlockUnlockedExamples.double_release_is_832 ⟨0,0⟩ 832

end VulnologyTests.Rejections.UnlockUnlockedExamples
