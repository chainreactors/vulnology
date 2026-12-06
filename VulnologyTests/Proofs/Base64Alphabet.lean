import Vulnology.CWE.Base64Alphabet

namespace VulnologyTests.Proofs.Base64Alphabet

theorem case_358_no_caller_requirement : (
open CWE CWE.StandardCheck CWE.StandardCheck.Base64 in let m := (Observation.mk true true true (some false)).model
ImproperlyImplementedSecurityCheckForStandard m () ∧ ¬ ImproperFollowingOfSpecificationByCaller (m.caller (fun _ _ _ _ _ => False)) ()
) :=
CWE.StandardCheck.Base64.wrong_check_without_caller_requirement

theorem case_358_both_kinds_of_failure : (
open CWE CWE.StandardCheck CWE.StandardCheck.Base64 in ∀ o : Observation, ImproperlyImplementedSecurityCheckForStandard o.model () ↔ o.required = true ∧ o.securityRelevant = true ∧ o.check ≠ some o.valid
) :=
CWE.StandardCheck.Base64.violation_iff

end VulnologyTests.Proofs.Base64Alphabet
