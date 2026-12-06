import Vulnology.CWE.PublicNonfinalVariable

namespace VulnologyTests.Proofs.PublicNonfinalVariable

theorem case_493_public_variable : (
open CWE in CriticalPublicVariableWithoutFinalModifier .publicAccess false True
) :=
by decide

theorem case_500_nonpublic_static_field : (
open CWE in ¬ PublicStaticFieldNotMarkedFinal (⟨⟨0, true, false⟩, .privateAccess⟩ : VisibleField Nat)
) :=
by decide

theorem case_493_critical_instance_without_500 : (
open CWE in let f := (⟨⟨0, false, false⟩, .publicAccess⟩ : VisibleField Nat); CriticalPublicVariableWithoutFinalModifier f.visibility f.isFinal True ∧ ¬ PublicStaticFieldNotMarkedFinal f
) :=
by decide

theorem case_500_ordinary_static_without_493 : (
open CWE in let f := (⟨⟨0, true, false⟩, .publicAccess⟩ : VisibleField Nat); PublicStaticFieldNotMarkedFinal f ∧ ¬ CriticalPublicVariableWithoutFinalModifier f.visibility f.isFinal False
) :=
by decide

theorem case_500_parent_criticality : (
open CWE in ∀ (f : VisibleField Nat) (critical : Prop), PublicStaticFieldNotMarkedFinal f → (CriticalPublicVariableWithoutFinalModifier f.visibility f.isFinal critical ↔ critical)
) :=
fun _ c h => CWE.VisibleField.critical_iff_of_public_static h c

end VulnologyTests.Proofs.PublicNonfinalVariable
