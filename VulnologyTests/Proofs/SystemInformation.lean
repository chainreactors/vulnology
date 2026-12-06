import Vulnology.CWE.SystemInformation

namespace VulnologyTests.Proofs.SystemInformation

theorem case_497_system_denial_parent : (
open CWE in ∀ {O A I R S L : Type} {m : InformationExposure O A I R} {p : SystemInformation O I R S L} {o}, ExposureOfSensitiveSystemInformation m p o → ExposureOfSensitiveInformation m o
) :=
CWE.SystemInformation.exposure

end VulnologyTests.Proofs.SystemInformation
