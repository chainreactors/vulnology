/-! Actual authority before reduction and at the approved control boundary.
An occurrence fixes the same execution context, resource and code point.
Required reductions are independent of attempted drops and return codes. -/
namespace CWE

structure PrivilegeReductionBoundary (Event : Type u) (Privilege : Type v) where
  inScope : Event → Prop
  reached : Event → Prop
  heldBefore : Event → Privilege → Prop
  mustDrop : Event → Privilege → Prop
  retained : Event → Privilege → Prop

abbrev PrivilegeReductionBoundary.Residual
    (m : PrivilegeReductionBoundary Event Privilege) (event : Event) (privilege : Privilege) : Prop :=
  m.heldBefore event privilege ∧ m.mustDrop event privilege ∧ m.retained event privilege

structure PrivilegedResourceHandoff (Event : Type u) (Actor : Type v) (Resource : Type w) (Privilege : Type x) where
  boundary : PrivilegeReductionBoundary Event Privilege
  recipient : Event → Actor
  target : Event → Resource
  transferred : Event → Prop
  recipientAuthority : Event → Actor → Privilege → Prop
  carried : Event → Resource → Privilege → Prop

/-! The boundary here is the first ordinary continuation after this privileged
operation, not an arbitrary later sample or the operation's own elevated state.
The source interpretation must establish that code-point binding. -/
structure PrivilegedOperationExit (Event : Type u) (Operation : Type v) (Privilege : Type w) where
  boundary : PrivilegeReductionBoundary Event Privilege
  operation : Event → Operation
  completed : Event → Operation → Prop
  requiredForOperation : Event → Operation → Privilege → Prop
  invokingAuthority : Event → Privilege → Prop

end CWE
