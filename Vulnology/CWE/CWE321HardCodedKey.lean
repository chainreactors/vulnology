import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CWE259HardCodedPassword

/-! CWE-321, Variant. Actual use of an embedded, unchangeable cryptographic
key, including non-authentication encryption/signing uses. The key need not
already have been extracted, guessed or used to impersonate anyone. -/
namespace CWE

abbrev UseOfHardCodedCryptographicKey (m : HardCodedCredential Site Deployment Credential) (site : Site) : Prop :=
  ∃ credential, m.At site credential ∧ m.use.kind credential = .cryptographicKey

theorem hardCodedKey_implies_hardCodedCredentials
    {m : HardCodedCredential Site Deployment Credential} {site}
    (weakness : UseOfHardCodedCryptographicKey m site) : UseOfHardCodedCredentials m site := by
  obtain ⟨credential, hard, _⟩ := weakness
  exact ⟨credential, hard⟩

end CWE
