import Vulnology.CWE.PrivilegeDefinition

/-! CWE-267, Base. A privilege enables an unintended unsafe capability even
for a proper recipient. Its contribution is real: the capability was not
available in the ambient context. No current assignment or exploit is required
for this property of the privilege definition. -/
namespace CWE

abbrev UnsafePrivilegeDefinition (m : PrivilegeDefinition Actor Privilege Capability) (actor : Actor) : Prop :=
  m.inScope actor ∧ ∃ privilege capability,
    m.properRecipient actor privilege ∧ m.allows actor (m.With actor privilege) capability ∧
      ¬ m.allows actor (m.background actor) capability ∧
      ¬ m.intended actor (m.With actor privilege) capability ∧ ¬ m.safe actor capability

theorem soundPrivilegeDefinition_excludes_unsafePrivilege
    {m : PrivilegeDefinition Actor Privilege Capability} (sound : m.Sound) (actor) :
    ¬ UnsafePrivilegeDefinition m actor := by
  rintro ⟨_, _, _, _, allowed, _, unintended, dangerous⟩
  exact m.sound_excludes_unsafe_grant sound allowed unintended dangerous

end CWE
