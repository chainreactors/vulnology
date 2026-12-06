import VulnologyTests.Assert
import VulnologyExamples.AuthenticationNameExamples

namespace VulnologyTests.Rejections.AuthenticationNameExamples

-- authentication-name-raw-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ¬ ImproperAlternateNameAuthentication (names rawNameOnly) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationNameExamples.repaired_excludes_name_failure _

-- authentication-name-unrelated-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ImproperAlternateNameAuthentication { names rawNameOnly with resolves := fun _ name target => name = target } AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationNameExamples.alias_missing_authentication

-- authentication-name-rejected-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationNameExamples in ImproperAlternateNameAuthentication (names rejectAll) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationNameExamples.alias_missing_authentication

end VulnologyTests.Rejections.AuthenticationNameExamples
