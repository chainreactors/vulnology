import Vulnology.CWE.AccessControl

/-! A real switch between contexts with different authority. Each actual
switch moment has its own expected/actual privilege-management interpretation,
so transient errors are visible even when final state is correct. Contextual
rights/spheres and intermediate obligations must share the same occurrence. -/
namespace CWE

structure PrivilegeContextSwitch (Event : Type u) (Context : Type v) (Moment : Type w)
    (Actor : Type x) (Privilege : Type y) (Capability : Type z) where
  inScope : Event → Prop
  occurred : Event → Prop
  source : Event → Context
  destination : Event → Context
  contextPrivileges : Event → Context → Actor → Privilege → Prop
  contextSphere : Event → Context → Actor → Capability → Prop
  during : Event → Moment → Prop
  management : Event → Moment → PrivilegeManagement Actor Privilege Capability

abbrev PrivilegeContextSwitch.DifferentAuthority
    {Context : Type v}
    (m : PrivilegeContextSwitch Event Context Moment Actor Privilege Capability) (event : Event) : Prop :=
  (∃ actor privilege, ¬ (m.contextPrivileges event (m.source event) actor privilege ↔
    m.contextPrivileges event (m.destination event) actor privilege)) ∨
  (∃ actor capability, ¬ (m.contextSphere event (m.source event) actor capability ↔
    m.contextSphere event (m.destination event) actor capability))

end CWE
