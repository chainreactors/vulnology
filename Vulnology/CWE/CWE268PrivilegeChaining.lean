import Vulnology.CWE.CWE267UnsafePrivilege

/-! CWE-268, Base. Two distinct, actually combinable privileges together
enable an unintended unsafe capability. Neither alone nor the same ambient
context provides that capability. Identical/alternative names and an already
unsafe single privilege cannot establish this combination witness. -/
namespace CWE

abbrev PrivilegeChaining (m : PrivilegeDefinition Actor Privilege Capability) (actor : Actor) : Prop :=
  m.inScope actor ∧ ∃ first second capability,
    first ≠ second ∧ m.combinable actor first second ∧
      m.allows actor (m.WithPair actor first second) capability ∧
      ¬ m.allows actor (m.With actor first) capability ∧
      ¬ m.allows actor (m.With actor second) capability ∧
      ¬ m.allows actor (m.background actor) capability ∧
      ¬ m.intended actor (m.WithPair actor first second) capability ∧ ¬ m.safe actor capability

theorem soundPrivilegeDefinition_excludes_chaining
    {m : PrivilegeDefinition Actor Privilege Capability} (sound : m.Sound) (actor) :
    ¬ PrivilegeChaining m actor := by
  rintro ⟨_, _, _, _, _, _, allowed, _, _, _, unintended, dangerous⟩
  exact m.sound_excludes_unsafe_grant sound allowed unintended dangerous

end CWE
