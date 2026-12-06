import VulnologyTests.Assert
import Vulnology.Mod.InputListProtection

namespace VulnologyTests.Rejections.InputListProtection

-- list-safe-allow-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in PermissiveAllowlist permissive 1
) :=
CWE.ListProtectionExamples.unsafe_explicitly_allowed

-- list-safe-omission-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in IncompleteDenylist incomplete 1
) :=
CWE.ListProtectionExamples.unsafe_input_omitted

-- list-deny-as-allow-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in PermissiveAllowlist incomplete 0
) :=
CWE.ListProtectionExamples.unsafe_explicitly_allowed

-- list-allow-as-deny-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in IncompleteDenylist permissive 20
) :=
CWE.ListProtectionExamples.unsafe_input_omitted

-- list-unrelated-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in PermissiveAllowlist notRelied 10
) :=
CWE.ListProtectionExamples.unsafe_explicitly_allowed

-- list-compensated-allow-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in ImproperInputValidation guardedAllow.validation 10
) :=
CWE.ListProtectionExamples.permissive_actual_acceptance

-- list-compensated-deny-overclaim
expect_proof_error
example : (
open CWE CWE.ListProtectionExamples in ImproperInputValidation guardedDeny.validation 10
) :=
CWE.ListProtectionExamples.incomplete_actual_acceptance

end VulnologyTests.Rejections.InputListProtection
