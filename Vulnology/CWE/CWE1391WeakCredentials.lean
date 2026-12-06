import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CredentialAcquisition

/-! CWE-1391, Class. An actually used credential can be calculated, derived,
reused or guessed by the approved unauthorized attacker. No authentication
bypass, successful identity establishment or cryptographic break is invented. -/
namespace CWE

abbrev UseOfWeakCredentials (m : CredentialAcquisition Site Deployment Credential Plan) (site : Site) : Prop :=
  ∃ credential, m.use.Used site credential ∧ m.Obtainable site credential

theorem unobtainableCredentials_exclude_weakUse
    {m : CredentialAcquisition Site Deployment Credential Plan} {site}
    (unobtainable : ∀ credential, m.use.Used site credential → ¬ m.Obtainable site credential) :
    ¬ UseOfWeakCredentials m site := by
  rintro ⟨credential, used, obtained⟩
  exact unobtainable credential used obtained

end CWE
