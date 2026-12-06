import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CWE1393DefaultPassword

/-! CWE-1394, Base. A default cryptographic key used for potentially critical
functionality, including cryptographic operations outside authentication. -/
namespace CWE

abbrev UseOfDefaultCryptographicKey (m : DefaultCredential Site Deployment Credential) (site : Site) : Prop :=
  m.use.potentiallyCritical site ∧ ∃ credential,
    m.At site credential ∧ m.use.kind credential = .cryptographicKey

theorem defaultKey_implies_defaultCredentials
    {m : DefaultCredential Site Deployment Credential} {site}
    (weakness : UseOfDefaultCryptographicKey m site) : UseOfDefaultCredentials m site := by
  obtain ⟨critical, credential, factory, _⟩ := weakness
  exact ⟨critical, credential, factory⟩

end CWE
