import Vulnology.CWE.InformationExposure

/-! Actual cleartext cookie storage is independent of cookie persistence,
access, successful reading and cryptographic strength. The same-information
cleartext relation is positive evidence, not a missing encryption attestation.
CWE-315's terminology includes publicly encoded but unencrypted content. -/
namespace CWE

structure CleartextCookieInformation (Occurrence Cookie Information : Type) where
  content : InformationContent Occurrence Cookie Information
  stored : Occurrence → Cookie → Prop
  cleartext : Cookie → Information → Prop

abbrev CleartextSensitiveCookie
    (m : CleartextCookieInformation Occurrence Cookie Information) (occurrence : Occurrence) : Prop :=
  ∃ cookie information, m.content.SensitiveAt occurrence cookie information ∧
    m.stored occurrence cookie ∧ m.cleartext cookie information

end CWE
