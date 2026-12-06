import Vulnology.CWE.Decision
import Vulnology.CWE.CWE287ImproperAuthentication

/-! CWE-1390, Class. Authentication is actually used, but its positive result
does not sufficiently prove the claimed identity. An absent check belongs to
missing authentication; a configured unused scheme is not an executed check. -/
namespace CWE

abbrev WeakAuthentication (m : Authentication Site Identity Evidence) (site : Site) : Prop :=
  m.Applies site ∧ (∃ decision, m.check site = some decision) ∧ ¬ m.CheckSufficient site

theorem weakAuthentication_implies_improperAuthentication
    {m : Authentication Site Identity Evidence} {site} (h : WeakAuthentication m site) :
    ImproperAuthentication m site := ⟨h.1, h.2.2⟩

theorem weakAuthentication_iff_unsupported_acceptance
    {m : Authentication Site Identity Evidence} {site} :
    WeakAuthentication m site ↔ m.Applies site ∧ m.check site = some true ∧ ¬ m.Proven site := by
  constructor
  · rintro ⟨applies, ⟨decision, present⟩, insufficient⟩
    rcases (Decision.unsound_iff_absent_or_false_acceptance (m.Proven site) (m.check site)).mp insufficient with
      absent | accepted
    · rw [absent] at present
      cases present
    · exact ⟨applies, accepted⟩
  · rintro ⟨applies, accepted, unsupported⟩
    exact ⟨applies, ⟨true, accepted⟩, fun sufficient =>
      unsupported (Decision.sound_accepted_implies_property sufficient accepted)⟩

theorem improperAuthentication_iff_missing_or_weak
    {m : Authentication Site Identity Evidence} {site} :
    ImproperAuthentication m site ↔
      (m.Applies site ∧ m.check site = none) ∨ WeakAuthentication m site := by
  constructor
  · rintro ⟨applies, insufficient⟩
    cases present : m.check site with
    | none => exact Or.inl ⟨applies, rfl⟩
    | some decision => exact Or.inr ⟨applies, ⟨decision, present⟩, insufficient⟩
  · rintro (⟨applies, absent⟩ | weak)
    · refine ⟨applies, ?_⟩
      rintro ⟨decision, present, _⟩
      rw [absent] at present
      cases present
    · exact weakAuthentication_implies_improperAuthentication weak

theorem Authentication.weak_at_claim {Site : Type u} {Identity : Type v} {Evidence : Type w}
    (m : Authentication Site Identity Evidence) {site identity}
    (applies : m.SiteApplies site) (claimed : m.claimed site = some identity)
    (accepted : m.check site = some true) (unsupported : ¬ m.supports site (m.evidence site) identity) :
    WeakAuthentication m site := by
  apply weakAuthentication_iff_unsupported_acceptance.mpr
  refine ⟨⟨applies,identity,claimed⟩,accepted,?_⟩
  rintro ⟨other,same,supported⟩
  exact unsupported (Option.some.inj (same.symm.trans claimed) ▸ supported)

theorem Authentication.nonacceptance_excludes_weak {Site : Type u} {Identity : Type v} {Evidence : Type w}
    (m : Authentication Site Identity Evidence) {site} (observed : m.check site ≠ some true) :
    ¬ WeakAuthentication m site :=
  fun bad => observed (weakAuthentication_iff_unsupported_acceptance.mp bad).2.1

end CWE
