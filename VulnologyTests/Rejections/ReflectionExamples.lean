import VulnologyTests.Assert
import VulnologyExamples.ReflectionExamples

namespace VulnologyTests.Rejections.ReflectionExamples

-- reflection-shared-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack weakModel (first sample) (query sample) (reply sharedProof sample) (submission sharedProof sample)
) :=
CWE.ReflectionExamples.role_separation_excludes_sample

-- reflection-wrong-role-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack wrongRoleModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample)
) :=
CWE.ReflectionExamples.role_separation_excludes_sample

-- reflection-ignored-check-safety-overclaim
expect_proof_error
example : (
open CWE CWE.ReflectionProtocol CWE.ReflectionExamples in
¬ AuthenticationReflectionAttack ignoredModel (first sample) (query sample) (reply serverProof sample) (submission serverProof sample)
) :=
CWE.ReflectionExamples.role_separation_excludes_sample

end VulnologyTests.Rejections.ReflectionExamples
