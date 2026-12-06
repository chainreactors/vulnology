import Vulnology.CWE.CommunicationOrigin
import Vulnology.CWE.SignedAuthenticitySource

namespace CWE.SignedAuthenticity

/-- The independent review names the public key whose signature establishes
the required source for this particular signed sample. -/
def Evidence.origin (e : Evidence) : OriginValidation Unit Unit :=
  ⟨e.model.verification.site, id, fun _ _ => e.reference.verified = true⟩

theorem origin_of_invalid_signed_receipt (e : Evidence) (h : e.violation) : OriginValidationError e.origin () :=
  ⟨h.1,h.2.1⟩

end CWE.SignedAuthenticity
