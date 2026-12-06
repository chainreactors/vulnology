import Vulnology.CWE.CryptographicStepBoundaries

namespace VulnologyTests.Proofs.CryptographicStepBoundaries

theorem case_325_missing_pad_position : (
open CWE CWE.CryptographicSteps CWE.CryptographicSteps.Examples in MissingCryptographicStep partialMask.model
) :=
CWE.CryptographicSteps.Examples.lost

theorem case_325_all_steps_implemented : (
open CWE CWE.CryptographicSteps CWE.CryptographicSteps.Examples in ¬ MissingCryptographicStep fullMask.model
) :=
CWE.CryptographicSteps.Examples.repaired

theorem case_325_retained_promise : (
open CWE CWE.CryptographicSteps CWE.CryptographicSteps.Examples in ¬ MissingCryptographicStep restrictedDomain.model
) :=
CWE.CryptographicSteps.Examples.equal_distributions

theorem case_325_without_1240 : (
open CWE CWE.CryptographicSteps CWE.CryptographicSteps.Examples in MissingCryptographicStep partialMask.model ∧ ¬ UseOfCryptographicPrimitiveWithRiskyImplementation ⟨some (),some subject,[()]⟩ (partialMask.model.findings subject () [])
) :=
CWE.CryptographicSteps.Examples.no_build_standard

theorem case_325_without_573 : (
open CWE CWE.CryptographicSteps CWE.CryptographicSteps.Examples in MissingCryptographicStep partialMask.model ∧ ¬ ImproperFollowingOfSpecificationByCaller (partialMask.model.contract (fun _ => False)) ()
) :=
CWE.CryptographicSteps.Examples.no_caller

end VulnologyTests.Proofs.CryptographicStepBoundaries
