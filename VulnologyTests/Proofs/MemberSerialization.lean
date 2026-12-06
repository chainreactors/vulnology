import Vulnology.CWE.MemberSerialization

namespace VulnologyTests.Proofs.MemberSerialization

theorem case_1070_all_contained_members_serializable : (
open CWE in ∀ {C I : Type} (m : MemberSerialization C I) (c : C), (∀ item, m.contains c item → m.writable item) → ¬ SerializableElementContainingNonSerializableMembers m c
) :=
@CWE.all_members_writable_excludes_1070

end VulnologyTests.Proofs.MemberSerialization
