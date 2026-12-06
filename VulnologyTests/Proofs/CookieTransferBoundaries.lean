import Vulnology.CWE.CookieTransferBoundaries

namespace VulnologyTests.Proofs.CookieTransferBoundaries

theorem case_565_ordinary_storage : (
open CWE CWE.CookieTransferExamples in RelianceOnCookieWithoutUserValidation operation true ∧ ¬ ExternalControlOfCriticalStateData ordinaryState ()
) :=
CWE.CookieTransferExamples.ordinary_storage

theorem case_565_local_enforcement : (
open CWE CWE.CookieTransferExamples in RelianceOnCookieWithoutUserValidation operation true ∧ ¬ ClientSideEnforcementOfServerSideSecurity localClient ()
) :=
CWE.CookieTransferExamples.local_enforcement

theorem case_565_approved_transfer : (
open CWE CWE.CookieTransferExamples in RelianceOnCookieWithoutUserValidation operation true ∧ ¬ IncorrectResourceTransferBetweenSpheres (SphereTransferExamples.transfer (operation.setting true) true)
) :=
CWE.CookieTransferExamples.approved_transfer

end VulnologyTests.Proofs.CookieTransferBoundaries
