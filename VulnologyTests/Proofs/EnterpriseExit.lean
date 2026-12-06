import Vulnology.CWE.EnterpriseExit

namespace VulnologyTests.Proofs.EnterpriseExit

theorem case_382_enterprise_call : (
CWE.J2EEUseOfSystemExit ⟨5, 2, true⟩ 2
) :=
by decide

theorem case_382_outside_deployment : (
¬ CWE.J2EEUseOfSystemExit ⟨5, 2, false⟩ 2
) :=
by decide

theorem case_382_other_target : (
¬ CWE.J2EEUseOfSystemExit ⟨5, 1, true⟩ 2
) :=
by decide

end VulnologyTests.Proofs.EnterpriseExit
