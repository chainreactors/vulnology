import Vulnology.Mod.ExceptionalHandling
import Vulnology.CWE.IncompleteCleanupModel
import Vulnology.CWE.ThrownCleanup

namespace CWE.ThrownCleanup

structure Observation where
  thrown : Bool
  unusual : Option Bool
  required : Option Nat
  afterBoundary : Option Nat

def Observation.model (o : Observation) : Model Unit Unit Unit Nat Nat where
  exceptions := ⟨fun _ => True, fun _ => True, fun _ _ => o.unusual = some true, fun _ _ => o.thrown⟩
  boundary := fun _ _ t => t = 1
  due := fun _ _ _ t => t = 1 ∧ o.required.isSome
  observed := fun _ _ t => if t = 1 then o.afterBoundary else none
  accepts := fun _ _ _ _ v => o.required == some v

abbrev Observation.violation (o : Observation) := ImproperCleanupOnThrownException o.model () () () 1

theorem Observation.violation_iff (o : Observation) :
    o.violation ↔ o.thrown ∧ o.required.any (fun v => o.afterBoundary.any (v != ·)) = true := by
  cases o with
  | mk thrown unusual required actual =>
    cases required <;> cases actual <;> simp [Observation.violation, ImproperCleanupOnThrownException, Observation.model, and_assoc]

instance (o : Observation) : Decidable o.violation := decidable_of_iff _ o.violation_iff.symm

def ordinaryFault : Observation := ⟨true,some false,some 2,some 3⟩

theorem routine_exception :
    ordinaryFault.violation ∧ ¬ ImproperExceptionalConditionHandling (ordinaryFault.model.handling () 1) () := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,_,_,_,unusual,_⟩
  cases unusual

/-- A persistent state field was read and still exists at the boundary. -/
def persistent : ResourceHistory Unit Nat :=
  ⟨⟨Nat.lt,Nat.lt_irrefl,Nat.lt_trans⟩,fun _ => False,fun _ t => t = 0,fun _ t => t = 1⟩

theorem persistent_field :
    ordinaryFault.violation ∧ ¬ IncompleteCleanup (ordinaryFault.model.cleanup persistent () ()) () 1 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨_,supporting,_⟩
  exact supporting

theorem missing_sample (o : Observation) (absent : o.afterBoundary = none) : ¬ o.violation := by
  rw [o.violation_iff, absent]
  cases o.required <;> simp

end CWE.ThrownCleanup
