import Vulnology.CWE.AuthenticationModel
import Vulnology.CWE.AuthenticationExecution

/-! CWE-290, Base. The scheme can actually establish an illegitimate claimed
identity for an actor able to present the evaluated material in this context.
Absence or a sound rejection can still be bypassed if its result is ignored.
No attack is inferred from a weak check alone, an unreachable path, a guessed
identity without material capability, or an authorized delegation. -/
namespace CWE

variable {Site : Type u} {Identity : Type v} {Evidence : Type w} {Actor : Type x}

abbrev AuthenticationSpoofing (m : AuthenticationExecution Site Identity Evidence Actor) (site : Site) : Prop :=
  m.authentication.SiteApplies site ∧ m.feasible site ∧ ∃ identity,
    m.authentication.claimed site = some identity ∧ ¬ m.legitimate site (m.actor site) identity ∧
      m.canPresent site (m.actor site) (m.authentication.evidence site) ∧ m.establishes site identity

theorem sufficientEnforcedAuthentication_with_evidenceSoundness_excludes_spoofing
    {m : AuthenticationExecution Site Identity Evidence Actor} {site}
    (sufficient : m.authentication.CheckSufficient site)
    (enforced : ∀ identity, m.establishes site identity → m.authentication.check site = some true)
    (evidenceSound : ∀ identity, m.authentication.supports site (m.authentication.evidence site) identity →
      m.legitimate site (m.actor site) identity) : ¬ AuthenticationSpoofing m site := by
  rintro ⟨_, _, identity, claimed, illegitimate, _, established⟩
  exact illegitimate (sufficientAuthentication_with_evidenceSoundness sufficient
    (enforced identity established) claimed (fun site identity => m.legitimate site (m.actor site) identity)
    (evidenceSound identity))

theorem spoofing_with_enforcement_and_evidenceSoundness_implies_improperAuthentication
    {m : AuthenticationExecution Site Identity Evidence Actor} {site}
    (h : AuthenticationSpoofing m site)
    (enforced : ∀ identity, m.establishes site identity → m.authentication.check site = some true)
    (evidenceSound : ∀ identity, m.authentication.supports site (m.authentication.evidence site) identity →
      m.legitimate site (m.actor site) identity) : ImproperAuthentication m.authentication site := by
  rcases h with ⟨applies, feasible, identity, claimed, illegitimate, presentable, established⟩
  refine ⟨⟨applies, identity, claimed⟩, ?_⟩
  intro sufficient
  exact sufficientEnforcedAuthentication_with_evidenceSoundness_excludes_spoofing sufficient enforced evidenceSound
    ⟨applies, feasible, identity, claimed, illegitimate, presentable, established⟩

theorem checkedSpoofing_implies_weakAuthentication
    {m : AuthenticationExecution Site Identity Evidence Actor} {site}
    (bad : AuthenticationSpoofing m site)
    (enforced : ∀ identity, m.establishes site identity → m.authentication.check site = some true)
    (sound : ∀ identity, m.authentication.supports site (m.authentication.evidence site) identity →
      m.legitimate site (m.actor site) identity) : WeakAuthentication m.authentication site := by
  obtain ⟨applies,_,identity,claim,illegitimate,_,established⟩ := bad
  exact m.authentication.weak_at_claim applies claim (enforced identity established)
    (fun supported => illegitimate (sound identity supported))

end CWE
