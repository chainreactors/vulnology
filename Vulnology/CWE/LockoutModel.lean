import Vulnology.CWE.AuthenticationAttemptProtocol

/-! Account lockout availability reuses the attempt protocol's actual histories,
keys and windows. Actor identity is distinct from the target account. Policy
acceptability and inexpensive attacker capability are independently approved;
neither is inferred merely from an authentication failure or a blocked event. -/
namespace CWE

structure AccountLockout (Request : Type) (Payload : Type) (Actor : Type) where
  actual : AuthenticationAttemptProtocol.Policy
  repair : AuthenticationAttemptProtocol.Policy
  initial : AuthenticationAttemptProtocol.State
  run : AuthenticationAttemptProtocol.Policy → AuthenticationAttemptProtocol.State →
    Request → AuthenticationAttemptProtocol.State
  attempt : Request → AuthenticationAttemptProtocol.Request Payload
  actor : Request → Actor
  legitimate : Actor → Nat → Prop
  authentic : Request → Prop
  canSubmit : Actor → Request → Prop
  easy : Actor → List Request → Prop
  acceptable : AuthenticationAttemptProtocol.Policy → Prop
  inScope : Request → Prop
  required : Request → Prop

abbrev AccountLockout.Step (m : AccountLockout Request Payload Actor)
    (policy : AuthenticationAttemptProtocol.Policy)
    (state : AuthenticationAttemptProtocol.State) (request : Request)
    (next : AuthenticationAttemptProtocol.State) : Prop :=
  next = m.run policy state request

/-- The observed outcome is an exact state transition appending one record for
the SAME account/time and retaining all earlier history, including errors. -/
abbrev AccountLockout.Outcome (m : AccountLockout Request Payload Actor)
    (policy : AuthenticationAttemptProtocol.Policy) (state : AuthenticationAttemptProtocol.State)
    (request : Request) (verdict : AuthenticationAttemptVerdict) : Prop :=
  m.run policy state request = AuthenticationAttemptProtocol.record state (m.attempt request) verdict

/-- Each attack step is a distinct feasible, attacker-controlled presentation
to this account, without the valid authentication possessed by the victim. -/
abbrev AccountLockout.Attack (m : AccountLockout Request Payload Actor)
    (attacker : Actor) (account : Nat) (trace : List Request) : Prop :=
  trace ≠ [] ∧ m.easy attacker trace ∧ ∀ request ∈ trace,
    m.actor request = attacker ∧ (m.attempt request).key = account ∧
      m.canSubmit attacker request ∧ ¬ m.authentic request

end CWE
