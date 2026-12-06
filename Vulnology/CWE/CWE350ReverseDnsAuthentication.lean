import Vulnology.CWE.ValidationSite
import Vulnology.CWE.AuthDns

/-! CWE-350, Variant, Draft. A security decision uses an actual reverse-DNS
name without correctly ensuring that the original address is associated with
that name. Check correctness and actual enforcement are separate obligations.
No automatic implication to a successful identity-spoofing attack is asserted. -/
namespace CWE

abbrev ImproperReverseDNSAssociation (m : ReverseDNSValidation Site Address Hostname) (site : Site) : Prop :=
  m.Applies site ∧ ¬ m.Ensured site

theorem ensuredDNSAssociation_excludes_reverseDNSWeakness
    {m : ReverseDNSValidation Site Address Hostname} {site} (ensured : m.Ensured site) :
    ¬ ImproperReverseDNSAssociation m site := fun h => h.2 ensured

theorem reverseDNSAdmission_without_association_is_improper
    {m : ReverseDNSValidation Site Address Hostname} {site} (applies : m.Applies site)
    (admitted : m.admitted site) (unassociated : ¬ m.Associated site) :
    ImproperReverseDNSAssociation m site :=
  ⟨applies, fun ensured => unassociated (ensured.2 admitted)⟩

end CWE
