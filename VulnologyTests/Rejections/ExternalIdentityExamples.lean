import VulnologyTests.Assert
import VulnologyExamples.ExternalIdentityExamples

namespace VulnologyTests.Rejections.ExternalIdentityExamples

-- 1470-valid-evidence-without-verification-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperExternalIdentityVerification (CWE.ExternalIdentityInterpretation.model CWE.ExternalIdentityExamples.known CWE.ExternalIdentityExamples.noVerification) ()
) :=
(CWE.ExternalIdentityExamples.valid_evidence_without_inspection_is_still_1470).2

-- 1470-nonce-only-safe-overclaim
expect_proof_error
example : (
¬ CWE.ImproperExternalIdentityVerification (CWE.ExternalIdentityInterpretation.model CWE.ExternalIdentityExamples.known ⟨some CWE.ExternalIdentityExamples.association, some (CWE.ExternalIdentityRuntime.inspect CWE.ExternalIdentityExamples.nonceChecks), true, none⟩) ()
) :=
(CWE.ExternalIdentityExamples.nonce_match_does_not_replace_complete_verification).2

-- 1470-unknown-response-is-absent-overclaim
expect_proof_error
example : (
CWE.ExternalIdentityRuntime.evaluate .checked CWE.ExternalIdentityExamples.environment none CWE.ExternalIdentityExamples.machine CWE.ExternalIdentityExamples.request = CWE.ExternalIdentityRuntime.evaluate .checked CWE.ExternalIdentityExamples.environment (some none) CWE.ExternalIdentityExamples.machine CWE.ExternalIdentityExamples.request
) :=
by decide

-- 1470-deny-all-preserves-availability-overclaim
expect_proof_error
example : (
(CWE.ExternalIdentityRuntime.evaluate .abortBefore CWE.ExternalIdentityExamples.environment CWE.ExternalIdentityExamples.response CWE.ExternalIdentityExamples.machine CWE.ExternalIdentityExamples.request).1.associations = (CWE.ExternalIdentityRuntime.evaluate .checked CWE.ExternalIdentityExamples.environment CWE.ExternalIdentityExamples.response CWE.ExternalIdentityExamples.machine CWE.ExternalIdentityExamples.request).1.associations
) :=
by decide

-- 1470-downstream-failure-erases-association-overclaim
expect_proof_error
example : (
(CWE.ExternalIdentityRuntime.evaluate .skipThenFail CWE.ExternalIdentityExamples.environment CWE.ExternalIdentityExamples.response CWE.ExternalIdentityExamples.machine CWE.ExternalIdentityExamples.request).1 = CWE.ExternalIdentityExamples.machine
) :=
by decide

end VulnologyTests.Rejections.ExternalIdentityExamples
