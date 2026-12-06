import Vulnology.CWE.ElementTypeDistinction
import Vulnology.CWE.DataAuthenticity

namespace CWE.ElementType
/-- Where the type distinction enforces origin verification on this receipt,
bind the observed incorrect behavior to admission of that invalid receipt.
An adequate check rejecting the same receipt supplies the parent contrast. -/
theorem origin_admission {K E R : Type} (o : DistinctionObservation K E) (kinds : List K) (insecure : E → Prop)
    (m : DataAuthenticity R) (r : R) (required : m.verification.Applies r)
    (unchecked : o.assumed ≠ some o.actual → m.verification.site.check r = none)
    (receipt : insecure o.effect → m.accepts r ∧ ¬ m.valid r)
    (control : ¬ insecure o.correctedEffect → m.rejectedWithAdequateVerification r)
    (bad : InsufficientTypeDistinction o kinds insecure) : InsufficientVerificationOfDataAuthenticity m r := by
  obtain ⟨_, _, mistake, harmful, corrected⟩ := bad
  obtain ⟨accepted, invalid⟩ := receipt harmful
  refine ⟨required, ?_, accepted, invalid, control corrected⟩
  change ¬ Decision.Correct _ _
  rw [unchecked mistake]
  exact Decision.absent_not_correct _

theorem authentic_element :
    ∃ (o : DistinctionObservation Bool Bool) (m : DataAuthenticity Unit),
      InsufficientTypeDistinction o [false,true] (· = true) ∧ ¬ InsufficientVerificationOfDataAuthenticity m () := by
  refine ⟨⟨false, some true, true, false⟩,
    ⟨⟨⟨fun _ => True, fun _ => True, fun _ => True, fun _ => some true⟩, fun _ => True⟩,
     fun _ => True, fun _ => True, fun _ => False⟩, by decide, DataAuthenticity.valid_receipt trivial⟩

end CWE.ElementType
