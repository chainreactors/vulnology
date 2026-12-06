import Vulnology.CWE.Decision

/-! Shared semantic vocabulary. Requests may include arbitrary actors, resources,
actions, states and histories. The host approves scope and policy independently
of candidate proofs. HTTP responses, role names and evidence formats stay outside. -/
namespace CWE

universe u v w

/-- Reference requirements, configured restrictions and effective capabilities.
`effective` describes possible access; observed execution is separate. -/
structure AccessControl (Request : Type u) where
  inScope : Request → Prop
  intended : Request → Prop
  specified : Request → Prop
  effective : Request → Prop

/-- `none` means no check; `some false` is a performed denial. Requests carry
exactly the actor/resource/action/context whose entitlement is being checked. -/
structure Authorization (Request : Type u) where
  access : AccessControl Request
  required : Request → Prop
  check : Request → Option Bool

abbrev Authorization.Applies (a : Authorization α) (request : α) : Prop :=
  a.access.inScope request ∧ a.required request

abbrev Authorization.DecisionCorrect (a : Authorization α) (request : α)
    (decision : Bool) : Prop :=
  Decision.Agrees (a.access.intended request) decision

abbrev Authorization.CheckCorrect (a : Authorization α) (request : α) : Prop :=
  Decision.Correct (a.access.intended request) (a.check request)

inductive PrivilegeOperation where
  | assign | modify | track | check
  deriving DecidableEq

/-- One privilege operation and its downstream interpretation. For assign/modify,
`expected` is the approved resulting entitlement state; for track it is the
actual entitlement state; for check it is the applicable entitlement decision.
`actual` is that operation's implemented output. `sphere` interprets either
output through the SAME downstream mechanism. -/
structure PrivilegeManagement (Actor : Type u) (Privilege : Type v)
    (Capability : Type w) where
  operation : PrivilegeOperation
  inScope : Actor → Prop
  expected : Actor → Privilege → Prop
  actual : Actor → Privilege → Prop
  sphere : (Actor → Privilege → Prop) → Actor → Capability → Prop

/-- The actor and surrounding request context stay fixed during key substitution.
Relations support aliases, missing keys and shared data. `accessible` denotes a
capability, not a response code. -/
structure KeyAccess (Actor : Type u) (Key : Type v) (Resource : Type w) where
  actor : Actor
  inScope : Prop
  original : Key
  replacement : Key
  canModify : Key → Key → Prop
  selects : Key → Resource → Prop
  belongsTo : Resource → Actor → Prop
  entitled : Resource → Prop
  accessible : Key → Resource → Prop

end CWE
