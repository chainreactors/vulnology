import Vulnology.CWE.PublicFinalizer

namespace VulnologyTests.Proofs.PublicFinalizer

theorem case_583_public_override : (
CWE.PublicFinalizerInMobileCode ⟨true, true, true⟩
) :=
by decide

theorem case_583_other_method : (
¬ CWE.PublicFinalizerInMobileCode ⟨false, true, true⟩
) :=
by decide

end VulnologyTests.Proofs.PublicFinalizer
