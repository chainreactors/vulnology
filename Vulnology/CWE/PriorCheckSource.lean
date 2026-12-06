import Vulnology.Theories.Material
import Vulnology.CWE.PriorLockCheck
import Vulnology.CWE.QueueLockObservation
import Vulnology.Theories.SourceInspectionRule

namespace CWE.PriorCheckSource
open QueueLock

structure Review extends QueueLock.Review where
  sensitive : Option Bool
  deriving Lean.FromJson

structure Evidence where
  observed : Observation
  sensitive : Bool

/-- Only the program's own completed queries enter this order. Position is
causal for this single-threaded execution of one admitted callable. -/
abbrev order : EventOrder.Strict Nat := ⟨Nat.lt, Nat.lt_irrefl, Nat.lt_trans⟩
instance (a : Nat) : DecidablePred (order.before a) := fun b => Nat.decLt a b

abbrev Evidence.violation (e : Evidence) := MissingLockCheck e.observed.operation
  (e.observed.checks.map fun (lock,t,result) => ⟨lock,t,result⟩)
  order (fun _ _ => e.sensitive = true) (fun _ _ => [e.observed.protecting])

def rule : SourceInspection.Rule Receipt Review Error Evidence where
  inspect r src sr rr a := do
    let o ← observe r src sr rr a.toReview
    return ⟨o, ← CheckedInput.require .unknownSensitivity a.sensitive⟩
  meaning := Evidence.violation
  decideMeaning _ := inferInstance

end CWE.PriorCheckSource
