import VulnologyTests.Assert
import VulnologyExamples.AuthenticationDataExamples

namespace VulnologyTests.Rejections.AuthenticationDataExamples

-- authentication-data-ip-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ IPAddressAuthentication (ip byAddress) request
) :=
open CWE.AuthenticationDataExamples in repaired_excludes_ip request

-- authentication-data-referer-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ RefererFieldAuthentication (referer byReferer) request
) :=
open CWE.AuthenticationDataExamples in repaired_excludes_referer request

-- authentication-data-immutable-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationDataProtocol CWE.AuthenticationDataExamples in ¬ AssumedImmutableAuthenticationData (immutable byIdentity) request
) :=
open CWE.AuthenticationDataExamples in repaired_excludes_immutable request

end VulnologyTests.Rejections.AuthenticationDataExamples
