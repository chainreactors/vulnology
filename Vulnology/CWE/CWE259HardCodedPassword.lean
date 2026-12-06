import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CWE798HardCodedCredentials

/-! CWE-259, Variant. A hard-coded password used for inbound or outbound
authentication. A password-shaped test literal or an unused embedded value
does not establish this occurrence. -/
namespace CWE

abbrev UseOfHardCodedPassword (m : HardCodedCredential Site Deployment Credential) (site : Site) : Prop :=
  m.use.Authenticates site ∧ ∃ credential, m.At site credential ∧ m.use.kind credential = .password

theorem hardCodedPassword_implies_hardCodedCredentials
    {m : HardCodedCredential Site Deployment Credential} {site}
    (weakness : UseOfHardCodedPassword m site) : UseOfHardCodedCredentials m site := by
  obtain ⟨_, credential, hard, _⟩ := weakness
  exact ⟨credential, hard⟩

end CWE
