import Vulnology.Theories.Material
import Vulnology.CWE.SignedSampleObservation
import Vulnology.CWE.CryptographicSignature

namespace CWE.SignedVerification

open SignedSamples

structure Policy where
  required : Option Bool
  deriving Lean.FromJson

structure Evidence extends Observation where
  required : Bool

def Evidence.model (e : Evidence) : SignatureVerification Unit Unit Unit Nat where
  received _ := True
  signatureFor _ _ _ := e.required = true
  observed _ _ _ actual := actual = some e.usedKey
  proper _ _ _ key := key = e.requiredKey

abbrev Evidence.violation (e : Evidence) := ImproperVerificationOfCryptographicSignature e.model ()

theorem Evidence.violation_iff (e : Evidence) :
    e.violation ↔ e.required = true ∧ e.usedKey ≠ e.requiredKey := by
  simp [Evidence.violation, ImproperVerificationOfCryptographicSignature, SpecifiedBehavior.Violation,
    SignatureVerification.behavior, Evidence.model]

instance (e : Evidence) : Decidable e.violation := decidable_of_iff _ e.violation_iff.symm

def rule : Rule Policy Evidence where
  meaning := Evidence.violation
  decideMeaning := fun _ => inferInstance
  interpret o p := do return ⟨o, ← CheckedInput.require .unknownPurpose p.required⟩

end CWE.SignedVerification
