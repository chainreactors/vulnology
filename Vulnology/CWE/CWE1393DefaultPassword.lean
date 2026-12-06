import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CWE1392DefaultCredentials

/-! CWE-1393, Base. A default password used for potentially critical
functionality; the credential kind is bound to the same actual use. -/
namespace CWE

abbrev UseOfDefaultPassword (m : DefaultCredential Site Deployment Credential) (site : Site) : Prop :=
  m.use.potentiallyCritical site ∧ ∃ credential, m.At site credential ∧ m.use.kind credential = .password

theorem defaultPassword_implies_defaultCredentials
    {m : DefaultCredential Site Deployment Credential} {site}
    (weakness : UseOfDefaultPassword m site) : UseOfDefaultCredentials m site := by
  obtain ⟨critical, credential, factory, _⟩ := weakness
  exact ⟨critical, credential, factory⟩

end CWE
