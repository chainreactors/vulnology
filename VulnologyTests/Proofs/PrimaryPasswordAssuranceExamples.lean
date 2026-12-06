import VulnologyExamples.PrimaryPasswordAssuranceExamples

namespace VulnologyTests.Proofs.PrimaryPasswordAssuranceExamples

theorem case_309_supported_identity : (
open CWE CWE.AuthenticationMethodUse.Examples CWE.AuthenticationProtocol CWE.AuthenticationExamples in
PasswordPrimaryAuthentication (passwordUse repaired) authentic ∧ ¬ WeakAuthentication (identityCheck repaired) authentic
) :=
CWE.AuthenticationMethodUse.Examples.supported_password_primary

theorem case_309_unsupported_identity : (
open CWE CWE.AuthenticationMethodUse.Examples CWE.AuthenticationProtocol CWE.AuthenticationExamples in
PasswordPrimaryAuthentication (passwordUse subjectOnly) invalidProof ∧ WeakAuthentication (identityCheck subjectOnly) invalidProof
) :=
CWE.AuthenticationMethodUse.Examples.unsupported_password_primary

end VulnologyTests.Proofs.PrimaryPasswordAssuranceExamples
