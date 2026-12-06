import Vulnology.CWE.Decision

/-! One actual identity-establishment site, including its approved evidence
and context. `supports` means the evaluated evidence sufficiently establishes
the SAME claimed identity, not merely that the claim happens to be true.
Session/delegated authentication may supply evidence established earlier when
it remains valid in this context; no per-request password check is assumed. -/
namespace CWE

structure Authentication (Site : Type u) (Identity : Type v) (Evidence : Type w) where
  inScope : Site → Prop
  reached : Site → Prop
  required : Site → Prop
  claimed : Site → Option Identity
  evidence : Site → Evidence
  supports : Site → Evidence → Identity → Prop
  check : Site → Option Bool

abbrev Authentication.Proven (m : Authentication Site Identity Evidence) (site : Site) : Prop :=
  ∃ identity, m.claimed site = some identity ∧ m.supports site (m.evidence site) identity

abbrev Authentication.SiteApplies (m : Authentication Site Identity Evidence) (site : Site) : Prop :=
  m.inScope site ∧ m.reached site ∧ m.required site

abbrev Authentication.Applies (m : Authentication Site Identity Evidence) (site : Site) : Prop :=
  m.SiteApplies site ∧ ∃ identity, m.claimed site = some identity

abbrev Authentication.CheckSufficient (m : Authentication Site Identity Evidence) (site : Site) : Prop :=
  Decision.Sound (m.Proven site) (m.check site)

structure CriticalAuthentication (Site : Type u) (Identity : Type v) (Evidence : Type w) (Function : Type x) where
  authentication : Authentication Site Identity Evidence
  functionality : Site → Function
  requiresProvableIdentity : Function → Prop
  significantResources : Function → Prop

/-- A sufficient check establishes a legitimate identity only under an approved
soundness interpretation of the evidence. Compilation cannot supply that link. -/
theorem sufficientAuthentication_with_evidenceSoundness
    {m : Authentication Site Identity Evidence} {site} {identity}
    (sound : m.CheckSufficient site) (accepted : m.check site = some true)
    (claimed : m.claimed site = some identity) (legitimate : Site → Identity → Prop)
    (evidenceSound : m.supports site (m.evidence site) identity → legitimate site identity) :
    legitimate site identity := by
  rcases Decision.sound_accepted_implies_property sound accepted with ⟨proven, same, supported⟩
  have equal : proven = identity := Option.some.inj (same.symm.trans claimed)
  exact evidenceSound (equal ▸ supported)

end CWE
