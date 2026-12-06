import Vulnology.Theories.Material
import Vulnology.CWE.SignedSampleObservation
import Vulnology.CWE.DataAuthenticity

namespace CWE.SignedAuthenticity

open SignedSamples

structure Policy where
  required : Option Bool
  validData : Option Bool
  adequateCriterion : Option String
  deriving Lean.FromJson

structure Evidence extends Observation where
  required : Bool
  valid : Bool

def Evidence.model (e : Evidence) : DataAuthenticity Unit where
  verification := ⟨⟨fun _ => True, fun _ => True, fun _ => e.required = true, fun _ => some e.actual.verified⟩,
    fun _ => e.reference.verified = true⟩
  valid _ := e.valid = true
  accepts _ := e.actual.rows ≠ []
  rejectedWithAdequateVerification _ := e.reference.rows = []

abbrev Evidence.violation (e : Evidence) := InsufficientVerificationOfDataAuthenticity e.model ()

theorem Evidence.violation_iff (e : Evidence) : e.violation ↔ e.required = true ∧
    e.actual.verified ≠ e.reference.verified ∧ e.actual.rows ≠ [] ∧ e.valid ≠ true ∧ e.reference.rows = [] := by
  have agrees (x y : Bool) : Decision.Correct (y = true) (some x) ↔ x = y := by
    cases x <;> cases y <;> simp [Decision.Correct, Decision.Agrees]
  simp [Evidence.violation, InsufficientVerificationOfDataAuthenticity, Evidence.model,
    InputValidation.Applies, InputValidation.Correct, agrees]

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

def rule : Rule Policy Evidence where
  meaning := Evidence.violation
  decideMeaning := fun _ => inferInstance
  interpret o p := do
    if p.adequateCriterion != some "designated-key-signature" then throw .unknownCriterion
    let req ← CheckedInput.require .unknownPurpose p.required
    let valid ← CheckedInput.require .unknownValidity p.validData
    return ⟨o, req, valid⟩

end CWE.SignedAuthenticity
