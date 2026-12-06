import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CredentialProvenance

/-! CWE-798, Base. Actual use of a static credential embedded in the product
that the administrator cannot replace without changing the product. Inbound,
outbound and cryptographic uses are retained; extraction is a separate fact. -/
namespace CWE

abbrev UseOfHardCodedCredentials (m : HardCodedCredential Site Deployment Credential) (site : Site) : Prop :=
  ∃ credential, m.At site credential

theorem replaceableCredentials_exclude_hardCoding
    {m : HardCodedCredential Site Deployment Credential} {site}
    (replaceable : ∀ credential, m.use.Used site credential → m.canReplace site credential) :
    ¬ UseOfHardCodedCredentials m site := by
  rintro ⟨credential, used, _, fixed⟩
  exact fixed (replaceable credential used)

end CWE
