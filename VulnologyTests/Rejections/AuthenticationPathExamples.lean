import VulnologyTests.Assert
import VulnologyExamples.AuthenticationPathExamples

namespace VulnologyTests.Rejections.AuthenticationPathExamples

-- authentication-path-bypass-safety-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in ¬ AlternateAuthenticationPath (paths alternate) AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationPathExamples.repaired_excludes_alternate_path _

-- authentication-path-unrelated-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in AlternateAuthenticationPath distinctFunctions AuthenticationExamples.noEvidence
) :=
CWE.AuthenticationPathExamples.alternate_path_bypasses

-- authentication-path-weak-as-missing-overclaim
expect_proof_error
example : (
open CWE CWE.AuthenticationProtocol CWE.AuthenticationPathExamples in AlternateAuthenticationPath (paths weakAlternate) AuthenticationExamples.stale
) :=
CWE.AuthenticationPathExamples.alternate_path_bypasses

end VulnologyTests.Rejections.AuthenticationPathExamples
