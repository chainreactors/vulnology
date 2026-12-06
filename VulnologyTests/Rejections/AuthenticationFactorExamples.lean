import VulnologyTests.Assert
import VulnologyExamples.AuthenticationFactorExamples

namespace VulnologyTests.Rejections.AuthenticationFactorExamples

-- authentication-factor-single-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ¬ SingleFactorAuthentication (factors singleFactor) AuthenticationExamples.authentic
) :=
CWE.AuthenticationFactorExamples.repaired_excludes_single_factor _

-- authentication-factor-credential-count-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ¬ SingleFactorAuthentication (factors countCredentials) AuthenticationExamples.authentic
) :=
CWE.AuthenticationFactorExamples.repaired_excludes_single_factor _

-- authentication-factor-unverified-kind-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationFactorProtocol CWE.AuthenticationFactorExamples in ¬ SingleFactorAuthentication (factors kindsOnly) AuthenticationExamples.authentic
) :=
CWE.AuthenticationFactorExamples.repaired_excludes_single_factor _

end VulnologyTests.Rejections.AuthenticationFactorExamples
