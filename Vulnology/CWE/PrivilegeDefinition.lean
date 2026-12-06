/-! Meanings of privileges under one approved ambient context. Permission
definitions and assignment correctness are different responsibilities.
Capabilities may include resource identity, actions and execution context. -/
namespace CWE

structure PrivilegeDefinition (Actor : Type u) (Privilege : Type v) (Capability : Type w) where
  inScope : Actor → Prop
  background : Actor → Privilege → Prop
  properRecipient : Actor → Privilege → Prop
  combinable : Actor → Privilege → Privilege → Prop
  allows : Actor → (Privilege → Prop) → Capability → Prop
  intended : Actor → (Privilege → Prop) → Capability → Prop
  safe : Actor → Capability → Prop

abbrev PrivilegeDefinition.With (m : PrivilegeDefinition Actor Privilege Capability)
    (actor : Actor) (privilege : Privilege) : Privilege → Prop :=
  fun right => m.background actor right ∨ right = privilege

abbrev PrivilegeDefinition.WithPair (m : PrivilegeDefinition Actor Privilege Capability)
    (actor : Actor) (first second : Privilege) : Privilege → Prop :=
  fun right => m.background actor right ∨ right = first ∨ right = second

abbrev PrivilegeDefinition.Sound (m : PrivilegeDefinition Actor Privilege Capability) : Prop :=
  ∀ actor rights capability, m.allows actor rights capability →
    m.intended actor rights capability ∨ m.safe actor capability

theorem PrivilegeDefinition.sound_excludes_unsafe_grant
    {m : PrivilegeDefinition Actor Privilege Capability} (sound : m.Sound) {actor rights capability}
    (allowed : m.allows actor rights capability) (unintended : ¬ m.intended actor rights capability)
    (dangerous : ¬ m.safe actor capability) : False :=
  (sound actor rights capability allowed).elim unintended dangerous

end CWE
