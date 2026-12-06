import Vulnology.CWE.WebThreadManagement

namespace VulnologyTests.Proofs.WebThreadManagement

theorem case_383_application_start : (
CWE.J2EEDirectUseOfThreads ⟨⟨(), 8, true⟩, true, .manage⟩
) :=
by decide

theorem case_383_observed_name : (
¬ CWE.J2EEDirectUseOfThreads ⟨⟨(), 9, true⟩, true, .inspect⟩
) :=
by decide

end VulnologyTests.Proofs.WebThreadManagement
