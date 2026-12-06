import Vulnology.Mod.PrivilegeContextSwitch
import Vulnology.CWE.AccessControl

namespace VulnologyTests.Proofs.PrivilegeContextSwitch__AccessControl

theorem case_270_to_269_same_event : (
open CWE in ∀ {E X T A P C : Type} (m : PrivilegeContextSwitch E X T A P C) (e : E), PrivilegeContextSwitchError m e → ∃ t a, m.during e t ∧ ImproperPrivilegeManagement (m.management e t) a
) :=
open CWE in fun _ _ bad => bad.2.2.2.2

end VulnologyTests.Proofs.PrivilegeContextSwitch__AccessControl
