import Vulnology.CWE.AuthenticationExecutionModel
import Vulnology.Theories.EventOrder
import Vulnology.Theories.TransitionSystem

/-! Domain-independent user sessions. Creation, session identity and the
authenticated principal are actual facts of the SAME occurrence. Session
identity is distinct from a bearer token, cookie, connection or log position. -/
namespace CWE

variable {Occurrence Session Identity Evidence Actor Moment : Type}

structure SessionLifecycle (Occurrence Session Identity Evidence Actor Moment : Type)
    extends EventOrder.Strict Moment where
  authentication : AuthenticationExecution Occurrence Identity Evidence Actor
  moment : Occurrence → Moment
  created : Occurrence → Session → Prop
  owner : Session → Identity
  userRelated : Session → Prop

abbrev SessionLifecycle.AuthenticatedSession
    (m : SessionLifecycle Occurrence Session Identity Evidence Actor Moment)
    (initial : Occurrence) (session : Session) (identity : Identity) : Prop :=
  m.created initial session ∧ m.owner session = identity ∧
    m.authentication.EstablishedClaim initial ∧
    m.authentication.authentication.claimed initial = some identity ∧
    m.authentication.authentication.Proven initial ∧
    m.authentication.authentication.check initial = some true

inductive SessionTimeoutKind where
  | inactivity | absolute
  deriving DecidableEq

/-- `none` is known absence of a configured timeout, never missing observation.
Duration units and the acceptable maximum are independently approved. -/
structure SessionTimeoutConfiguration (Occurrence Session Identity Evidence Actor Moment : Type) where
  lifecycle : SessionLifecycle Occurrence Session Identity Evidence Actor Moment
  inScope : Occurrence → Session → Prop
  required : Occurrence → Session → SessionTimeoutKind → Prop
  configured : Occurrence → Session → SessionTimeoutKind → Option Nat
  maximum : Occurrence → Session → SessionTimeoutKind → Nat

structure SessionInvalidation (Occurrence Session Identity Evidence Actor Moment : Type) where
  lifecycle : SessionLifecycle Occurrence Session Identity Evidence Actor Moment
  inScope : Occurrence → Prop
  reached : Occurrence → Prop
  session : Occurrence → Option Session
  required : Occurrence → Session → Prop
  terminated : Occurrence → Session → Prop

/-- The independently approved transition contract can constrain creation,
configuration, use, renewal, identifier replacement, revocation or termination.
It is not defined as the disjunction of the currently implemented leaf CWEs. -/
structure SessionManagement (Occurrence Session Identity Evidence Actor Moment State Event : Type) where
  lifecycle : SessionLifecycle Occurrence Session Identity Evidence Actor Moment
  inScope : Session → Prop
  initial : State
  actual : State → Event → State → Prop
  contract : State → Event → State → Prop
  session : Event → Option Session

end CWE
