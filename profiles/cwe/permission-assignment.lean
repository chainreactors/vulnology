/-! A permission-setting occurrence, independent of access-time enforcement.
The event fixes the target and reference policy. `actual` is configured authority,
not an observed read/write. Actors, resources and actions remain arbitrary types. -/
namespace CWE

inductive PermissionPhase where
  | installation
  | runtime
  deriving DecidableEq

structure PermissionAssignment (Event : Type u) (Actor : Type v) (Resource : Type w) (Action : Type x) where
  inScope : Event → Prop
  occurred : Event → Prop
  target : Event → Resource
  phase : Event → PermissionPhase
  intended : Event → Actor → Resource → Action → Prop
  actual : Event → Actor → Resource → Action → Prop

abbrev PermissionAssignment.UnintendedGrant
    (m : PermissionAssignment Event Actor Resource Action) (event : Event) (actor : Actor) (action : Action) : Prop :=
  m.actual event actor (m.target event) action ∧ ¬ m.intended event actor (m.target event) action

structure CriticalPermissions (Event : Type u) (Actor : Type v) (Resource : Type w) (Action : Type x) where
  assignment : PermissionAssignment Event Actor Resource Action
  critical : Resource → Prop
  readOrModify : Action → Prop

structure InstallationPermissions (Event : Type u) (Actor : Type v) (Resource : Type w) (Action : Type x) where
  assignment : PermissionAssignment Event Actor Resource Action
  installedFile : Event → Resource → Prop
  modifies : Action → Prop

structure InheritedPermissions (Event : Type u) (Actor : Type v) (Resource : Type w) (Action : Type x) where
  assignment : PermissionAssignment Event Actor Resource Action
  source : Event → Resource
  sourcePermissions : Event → Actor → Action → Prop
  propagated : Event → Actor → Action → Prop
  productDefined : Event → Prop
  created : Event → Prop
  userAware : Event → Prop
  userInvolved : Event → Prop

structure RuntimePermissions (Event : Type u) (Actor : Type v) (Resource : Type w) (Action : Type x) where
  assignment : PermissionAssignment Event Actor Resource Action
  userSpecified : Event → Prop
  userPolicy : Event → Actor → Action → Prop

inductive PermissionPreservationOperation where
  | copy
  | restore
  | share
  deriving DecidableEq

structure PermissionPreservation (Event : Type u) (Actor : Type v) (Resource : Type w) (Action : Type x) where
  assignment : PermissionAssignment Event Actor Resource Action
  source : Event → Resource
  operation : Event → PermissionPreservationOperation
  required : Event → Prop
  sourcePermissions : Event → Actor → Action → Prop
  mapsActor : Event → Actor → Actor → Prop

abbrev PermissionPreservation.Expected
    (m : PermissionPreservation Event Actor Resource Action) (event : Event) (actor : Actor) (action : Action) : Prop :=
  ∃ origin, m.sourcePermissions event origin action ∧ m.mapsActor event origin actor

end CWE
