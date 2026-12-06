import VulnologyTests.Assert
import VulnologyExamples.CredentialLifetimeExamples

namespace VulnologyTests.Rejections.CredentialLifetimeExamples

-- 1472-generation-safe-overclaim
expect_proof_error
example : (
¬ CWE.GenerationOfCredentialWithLongExpiration (CWE.CredentialLifetimeInterpretation.model CWE.CredentialLifetimeExamples.bad CWE.CredentialLifetimeExamples.generated) ()
) :=
CWE.CredentialLifetimeExamples.generation_is_1472

-- 1472-reliance-safe-overclaim
expect_proof_error
example : (
¬ CWE.GenerationOfCredentialWithLongExpiration (CWE.CredentialLifetimeInterpretation.model CWE.CredentialLifetimeExamples.bad CWE.CredentialLifetimeExamples.relied) ()
) :=
CWE.CredentialLifetimeExamples.reliance_is_1472

-- 1472-receipt-is-generation-overclaim
expect_proof_error
example : (
CWE.GenerationOfCredentialWithLongExpiration (CWE.CredentialLifetimeInterpretation.model CWE.CredentialLifetimeExamples.bad CWE.CredentialLifetimeExamples.received) ()
) :=
CWE.CredentialLifetimeExamples.generation_is_1472

-- 1472-unknown-lifetime-is-nonexpiration-overclaim
expect_proof_error
example : (
CWE.CredentialLifetimeRuntime.evaluate .unchecked { CWE.CredentialLifetimeExamples.environment with lifetimes := some [(CWE.CredentialLifetimeExamples.key, none)] } CWE.CredentialLifetimeExamples.state CWE.CredentialLifetimeExamples.request = CWE.CredentialLifetimeRuntime.evaluate .unchecked CWE.CredentialLifetimeExamples.neverEnvironment CWE.CredentialLifetimeExamples.state CWE.CredentialLifetimeExamples.request
) :=
by decide

-- 1472-deny-all-preserves-availability-overclaim
expect_proof_error
example : (
(CWE.CredentialLifetimeRuntime.evaluate .denyAll CWE.CredentialLifetimeExamples.legalEnvironment CWE.CredentialLifetimeExamples.state CWE.CredentialLifetimeExamples.request).1 = (CWE.CredentialLifetimeRuntime.evaluate .checked CWE.CredentialLifetimeExamples.legalEnvironment CWE.CredentialLifetimeExamples.state CWE.CredentialLifetimeExamples.request).1
) :=
by decide

end VulnologyTests.Rejections.CredentialLifetimeExamples
