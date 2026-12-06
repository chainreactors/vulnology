import Vulnology.CWE.PrivateVariableAccess

namespace VulnologyTests.Proofs.PrivateVariableAccess

theorem private_variable_access_structure : (
open CWE CWE.Encapsulation in ∀ e : SelectedAccess, e.structural = true ↔ PublicMethodAccessesPrivateVariable e.model e.methodSite e.variableSite
) :=
open CWE CWE.Encapsulation in SelectedAccess.structural_iff

theorem private_variable_access_critical_access : (
open CWE CWE.Encapsulation in ∀ e : SelectedAccess, e.violated = true ↔ AccessToCriticalPrivateVariableViaPublicMethod e.model e.Critical e.methodSite e.variableSite
) :=
open CWE CWE.Encapsulation in SelectedAccess.violated_iff

theorem private_variable_access_noncritical : (
open CWE CWE.Encapsulation in let e : SelectedAccess := ⟨2, 1, .publicAccess, .privateAccess, [7], false⟩; e.structural = true ∧ e.violated = false
) :=
open CWE CWE.Encapsulation in And.intro rfl rfl

theorem private_variable_access_protected : (
open CWE CWE.Encapsulation in (SelectedAccess.mk 2 1 .protectedAccess .privateAccess [7] true).violated = false
) :=
open CWE CWE.Encapsulation in rfl

theorem private_variable_access_unused : (
open CWE CWE.Encapsulation in (SelectedAccess.mk 2 1 .publicAccess .privateAccess [] true).violated = false
) :=
open CWE CWE.Encapsulation in rfl

end VulnologyTests.Proofs.PrivateVariableAccess
