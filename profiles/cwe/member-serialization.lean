namespace CWE

/-- One serialization protocol and storage contract. Eligibility of a container
and the ability to encode each of its member elements are distinct facts. -/
structure MemberSerialization (Container Item : Type) where
  inProduct : Container → Prop
  serializable : Container → Prop
  storable : Container → Prop
  contains : Container → Item → Prop
  writable : Item → Prop

def SerializableElementContainingNonSerializableMembers (m : MemberSerialization C I) (container : C) : Prop :=
  m.inProduct container ∧ m.serializable container ∧ m.storable container ∧
    ∃ item, m.contains container item ∧ ¬ m.writable item

theorem all_members_writable_excludes_1070 (m : MemberSerialization C I) (c : C)
    (complete : ∀ item, m.contains c item → m.writable item) :
    ¬ SerializableElementContainingNonSerializableMembers m c := by
  rintro ⟨_, _, _, item, member, missing⟩
  exact missing (complete item member)

end CWE
