import VulnologyTests.Assert
import VulnologyExamples.ClientTrustExamples

namespace VulnologyTests.Rejections.ClientTrustExamples

-- client-trust-client-authentication-overclaim
expect_proof_error
example : (
¬ CWE.UseOfClientSideAuthentication (CWE.ClientTrustInterpretation.clientAuthentication (CWE.ClientTrustProtocol.execute .clientAuthentication) CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial) ()
) :=
CWE.ClientTrustInterpretation.checked_no_603 CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authenticationAttack CWE.ClientTrustProtocol.initial

-- client-trust-client-authorization-overclaim
expect_proof_error
example : (
¬ CWE.ClientSideEnforcementOfServerSideSecurity (CWE.ClientTrustInterpretation.client (CWE.ClientTrustProtocol.execute .clientAuthorization) CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack CWE.ClientTrustProtocol.initial) ()
) :=
CWE.ClientTrustInterpretation.checked_no_602 CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.authorizationAttack CWE.ClientTrustProtocol.initial

-- client-trust-parameter-claim-overclaim
expect_proof_error
example : (
¬ CWE.RelianceOnUntrustedInputs (CWE.ClientTrustInterpretation.security (CWE.ClientTrustProtocol.execute .parameterClaim) CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.parameterAttack CWE.ClientTrustProtocol.initial) ()
) :=
CWE.ClientTrustInterpretation.checked_no_807 CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.parameterAttack CWE.ClientTrustProtocol.initial

-- client-trust-cookie-claim-overclaim
expect_proof_error
example : (
¬ CWE.RelianceOnCookiesWithoutValidation (CWE.ClientTrustInterpretation.cookie (CWE.ClientTrustProtocol.execute .cookieClaim) CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.cookieAttack CWE.ClientTrustProtocol.initial) ()
) :=
CWE.ClientTrustInterpretation.checked_no_784 CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.cookieAttack CWE.ClientTrustProtocol.initial

-- client-trust-cookie-validation-label-overclaim
expect_proof_error
example : (
CWE.ClientTrustProtocol.CookieValid CWE.ClientTrustExamples.environment CWE.ClientTrustExamples.context (some CWE.ClientTrustExamples.otherUserCookie)
) :=
by decide

-- client-trust-known-empty-is-unknown-overclaim
expect_proof_error
example : (
CWE.ClientTrustProtocol.interpretEnvironment (some (CWE.ClientTrustProtocol.snapshotEnvironment ⟨[], [], [], []⟩)) = .error .unknownEnvironment
) :=
by rfl

end VulnologyTests.Rejections.ClientTrustExamples
