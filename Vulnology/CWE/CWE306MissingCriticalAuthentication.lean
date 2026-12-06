import Vulnology.CWE.Decision
import Vulnology.CWE.CWE1390WeakAuthentication

/-! CWE-306, Base. No authentication is performed for reached functionality
that needs provable identity or consumes significant resources. Anonymous use
may have no identity claim: the catalogue edge to 287 cannot invent one.
Existing valid session authentication is a performed proof in its valid scope. -/
namespace CWE

abbrev MissingCriticalAuthentication
    (m : CriticalAuthentication Site Identity Evidence Function) (site : Site) : Prop :=
  m.authentication.inScope site ∧ m.authentication.reached site ∧
    (m.requiresProvableIdentity (m.functionality site) ∨ m.significantResources (m.functionality site)) ∧
      m.authentication.check site = none

theorem missingCriticalAuthentication_with_claim_implies_improperAuthentication
    {m : CriticalAuthentication Site Identity Evidence Function} {site}
    (h : MissingCriticalAuthentication m site) (required : m.authentication.required site)
    (claim : ∃ identity, m.authentication.claimed site = some identity) :
    ImproperAuthentication m.authentication site := by
  refine ⟨⟨⟨h.1, h.2.1, required⟩, claim⟩, ?_⟩
  rintro ⟨decision, present, _⟩
  rw [h.2.2.2] at present
  cases present

theorem performedAuthentication_excludes_missingCriticalAuthentication
    {m : CriticalAuthentication Site Identity Evidence Function} {site}
    (performed : ∃ decision, m.authentication.check site = some decision) :
    ¬ MissingCriticalAuthentication m site := by
  rintro ⟨_, _, _, absent⟩
  rcases performed with ⟨decision, present⟩
  rw [absent] at present
  cases present

end CWE
