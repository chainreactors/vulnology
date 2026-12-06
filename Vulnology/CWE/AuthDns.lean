import Vulnology.CWE.ValidationSite

/-! Association checks for names actually obtained by reverse resolution.
The two resolution relations are tied to THIS occurrence, not merely matching
name strings. Trusted resolution is an approved source/authority relation;
it is independent of a name's authorization for a security action. -/
namespace CWE

structure ReverseDNSValidation (Site : Type u) (Address : Type v) (Hostname : Type w) where
  site : ValidationSite Site
  address : Site → Address
  hostname : Site → Option Hostname
  reverseObserved : Site → Address → Hostname → Prop
  forwardObserved : Site → Hostname → Address → Prop
  trustedResolution : Site → Hostname → Prop
  usedForSecurity : Site → Hostname → Prop
  admitted : Site → Prop

abbrev ReverseDNSValidation.Associated (m : ReverseDNSValidation Site Address Hostname) (site : Site) : Prop :=
  ∃ name, m.hostname site = some name ∧ m.trustedResolution site name ∧
    m.forwardObserved site name (m.address site)

abbrev ReverseDNSValidation.validation (m : ReverseDNSValidation Site Address Hostname) : InputValidation Site where
  site := m.site
  property := m.Associated

abbrev ReverseDNSValidation.Applies (m : ReverseDNSValidation Site Address Hostname) (site : Site) : Prop :=
  m.validation.Applies site ∧ ∃ name, m.hostname site = some name ∧
    m.reverseObserved site (m.address site) name ∧ m.usedForSecurity site name

abbrev ReverseDNSValidation.Ensured (m : ReverseDNSValidation Site Address Hostname) (site : Site) : Prop :=
  m.validation.Correct site ∧ (m.admitted site → m.Associated site)

theorem correctEnforcedDNSCheck_ensures_association {m : ReverseDNSValidation Site Address Hostname} {site}
    (correct : m.validation.Correct site)
    (enforced : m.admitted site → m.site.check site = some true) : m.Ensured site :=
  ⟨correct, fun admitted => Decision.accepted_implies_property correct (enforced admitted)⟩

end CWE
