import Vulnology.CWE.CredentialUse
import Vulnology.CWE.CWE321HardCodedKey

/-! CWE-1392, Base. A shared, administrator-changeable factory credential is
actually used for potentially critical functionality. Merely shipping an
inactive default, a per-installation secret, or a noncritical use is different. -/
namespace CWE

abbrev UseOfDefaultCredentials (m : DefaultCredential Site Deployment Credential) (site : Site) : Prop :=
  m.use.potentiallyCritical site ∧ ∃ credential, m.At site credential

theorem replacedFactoryCredential_excludes_defaultUse
    {m : DefaultCredential Site Deployment Credential} {site}
    (replaced : ∀ credential, m.use.Used site credential →
      m.factory (m.use.deployment site) ≠ some credential) : ¬ UseOfDefaultCredentials m site := by
  rintro ⟨_, credential, used, factory, _⟩
  exact replaced credential used factory

end CWE
