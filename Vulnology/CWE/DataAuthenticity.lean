import Vulnology.CWE.ValidationSite

namespace CWE

/-- Each receipt fixes the data, claimed provenance and use. The effective
verification may concern the origin or another authenticity requirement.
The contrast keeps this receipt and all other processing conditions fixed. -/
structure DataAuthenticity (Receipt : Type) where
  verification : InputValidation Receipt
  valid : Receipt → Prop
  accepts : Receipt → Prop
  rejectedWithAdequateVerification : Receipt → Prop

def InsufficientVerificationOfDataAuthenticity (m : DataAuthenticity R) (r : R) : Prop :=
  m.verification.Applies r ∧ ¬ m.verification.Correct r ∧ m.accepts r ∧ ¬ m.valid r ∧
    m.rejectedWithAdequateVerification r

namespace DataAuthenticity

theorem rejected_receipt {m : DataAuthenticity R} {r} (stopped : ¬ m.accepts r) :
    ¬ InsufficientVerificationOfDataAuthenticity m r := fun h => stopped h.2.2.1

theorem unrelated_acceptance {m : DataAuthenticity R} {r} (persists : ¬ m.rejectedWithAdequateVerification r) :
    ¬ InsufficientVerificationOfDataAuthenticity m r := fun h => persists h.2.2.2.2

theorem valid_receipt {m : DataAuthenticity R} {r} (valid : m.valid r) :
    ¬ InsufficientVerificationOfDataAuthenticity m r := fun h => h.2.2.2.1 valid

end DataAuthenticity
end CWE
