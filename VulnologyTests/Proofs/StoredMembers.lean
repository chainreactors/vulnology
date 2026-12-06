import Vulnology.CWE.StoredMembers

namespace VulnologyTests.Proofs.StoredMembers

theorem case_1070_finite_member_contract : (
open CWE.StoredMembers in ∀ e : Evidence, e.test = true ↔ e.meaning
) :=
CWE.StoredMembers.Evidence.correct

theorem case_1070_absent_value_with_unsupported_type : (
open CWE.StoredMembers in ∃ members, (Evidence.mk true members ⟨true, .streamFields, .declaredType⟩).meaning ∧ ¬ (Evidence.mk true members ⟨true, .streamFields, .initialValue⟩).meaning
) :=
CWE.StoredMembers.absent_value_boundary

end VulnologyTests.Proofs.StoredMembers
