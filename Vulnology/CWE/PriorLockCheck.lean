import Vulnology.CWE.LockOperation
import Vulnology.Theories.EventOrder

namespace CWE

/-- A completed query of the lock's presence is a check even if its result
was false. The query time must precede this specific sensitive operation. -/
structure LockPresenceObservation (Lock Moment : Type) where
  lock : Lock
  moment : Moment
  present : Bool
  deriving DecidableEq

/-- The inventory of applicable lock identities and the checks are scoped to
the selected operation. Any one of these identities satisfies this check. -/
def MissingLockCheck {R T L : Type} (o : LockOperation R T) (checks : List (LockPresenceObservation L T))
    (order : EventOrder.Strict T) (sensitive : R → T → Prop) (relevant : R → T → List L) : Prop :=
  o.atUse fun t => sensitive o.resource t ∧ relevant o.resource t ≠ [] ∧
    ¬ ∃ c ∈ checks, c.lock ∈ relevant o.resource t ∧ order.before c.moment t

instance {R T L : Type} [DecidableEq T] [DecidableEq L] (o : LockOperation R T)
    (checks : List (LockPresenceObservation L T)) (order : EventOrder.Strict T)
    (sensitive : R → T → Prop) (relevant : R → T → List L)
    [∀ a, DecidablePred (order.before a)] [∀ r, DecidablePred (sensitive r)] :
    Decidable (MissingLockCheck o checks order sensitive relevant) := by
  unfold MissingLockCheck
  infer_instance

end CWE
