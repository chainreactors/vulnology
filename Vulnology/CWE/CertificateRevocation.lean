import Vulnology.CWE.CertificateValidationModel

/-! Revocation reference status is bound to this certificate, issuer and time.
Unknown is distinct from good and revoked. Unknown handling is independently
approved policy; known revocation is never acceptable under that policy. A
missing check remains missing even if the reference policy allows unknown. -/
namespace CWE

inductive CertificateRevocationStatus where
  | good | revoked | unknown
  deriving DecidableEq

def CertificateRevocationStatus.Acceptable (unknownAllowed : Prop) : CertificateRevocationStatus → Prop
  | .good => True
  | .revoked => False
  | .unknown => unknownAllowed

instance (unknownAllowed : Prop) [Decidable unknownAllowed] (status : CertificateRevocationStatus) :
    Decidable (status.Acceptable unknownAllowed) := by
  cases status <;> unfold CertificateRevocationStatus.Acceptable <;> infer_instance

structure CertificateRevocation (Occurrence : Type u) (Certificate : Type v) where
  site : ValidationSite Occurrence
  certificate : Occurrence → Certificate
  status : Occurrence → Certificate → CertificateRevocationStatus
  unknownAllowed : Occurrence → Prop

variable {Occurrence : Type u} {Certificate : Type v}

def CertificateRevocation.Acceptable (m : CertificateRevocation Occurrence Certificate)
    (occurrence : Occurrence) (certificate : Certificate) : Prop :=
  (m.status occurrence certificate).Acceptable (m.unknownAllowed occurrence)

instance (m : CertificateRevocation Occurrence Certificate) (occurrence certificate)
    [Decidable (m.unknownAllowed occurrence)] : Decidable (m.Acceptable occurrence certificate) :=
  inferInstanceAs (Decidable ((m.status occurrence certificate).Acceptable (m.unknownAllowed occurrence)))

abbrev CertificateRevocation.validation
    (m : CertificateRevocation Occurrence Certificate) : CertificateValidation Occurrence Certificate where
  site := m.site
  certificate := m.certificate
  valid := m.Acceptable

end CWE
