import Vulnology.Theories.SpecifiedBehavior

namespace CWE

/-- Each requirement concerns the signature for the particular data at a
receipt. An observed omission and the absence of any observation are distinct.
Proper verification includes the approved key, algorithm, operands and use
of the verifier, even when two implementations happen to return the same bit. -/
structure SignatureVerification (Receipt Data Signature Call : Type) where
  received : Receipt → Prop
  signatureFor : Receipt → Data → Signature → Prop
  observed : Receipt → Data → Signature → Option Call → Prop
  proper : Receipt → Data → Signature → Call → Prop

def SignatureVerification.behavior (m : SignatureVerification R D S C) :
    SpecifiedBehavior.Model R D S (Option C) where
  inScope := m.received
  specified := m.signatureFor
  performs := m.observed
  conforms r d s actual := ∃ call, actual = some call ∧ m.proper r d s call

def ImproperVerificationOfCryptographicSignature (m : SignatureVerification R D S C) (r : R) : Prop :=
  SpecifiedBehavior.Violation m.behavior r

namespace SignatureVerification

theorem omitted {m : SignatureVerification R D S C} {r d s}
    (received : m.received r) (required : m.signatureFor r d s) (seen : m.observed r d s none) :
    ImproperVerificationOfCryptographicSignature m r :=
  ⟨received, d, s, none, required, seen, fun ⟨_, impossible, _⟩ => Option.noConfusion impossible⟩

theorem unobserved {m : SignatureVerification R D S C} {r}
    (unknown : ∀ d s actual, ¬ m.observed r d s actual) : ¬ ImproperVerificationOfCryptographicSignature m r :=
  SpecifiedBehavior.absent_performances_exclude_attribution unknown

end SignatureVerification
end CWE
