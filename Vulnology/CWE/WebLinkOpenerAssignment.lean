import Vulnology.CWE.WebLinkOpener
import Vulnology.Mod.PrivilegeAssignment

namespace CWE.WebLinkOpener
variable {U L S W P Right : Type} {m : Model U L S W P} {u : U}

/-- Assigning this target's capability to write the protected opener property
must be independently linked to an actual privilege assignment occurrence. -/
theorem to_266 (bad : WebLinkToUntrustedTargetWithOpenerAccess m u)
    (a : PrivilegeAssignment S Right (W × P))
    (assigned : ∀ l, m.produced u l → a.occurred (m.target l))
    (operation : a.management.operation = .assign)
    (scope : ∀ l, m.produced u l → a.management.inScope (m.target l))
    (effective : ∀ l p, m.opener u l (m.target l) (m.protectedWindow u) →
      m.writable u (m.target l) (m.protectedWindow u) p = some true →
      a.management.sphere a.management.actual (m.target l) (m.protectedWindow u,p))
    (prohibited : ∀ s p, m.controlled u s = some false → m.trusted u s = some false →
      m.critical u (m.protectedWindow u) p → ¬ a.management.sphere a.management.expected s (m.protectedWindow u,p)) :
    ∃ l, m.produced u l ∧ IncorrectPrivilegeAssignment a (m.target l) := by
  obtain ⟨l,p,produced,_,outside,untrusted,opener,critical,write⟩ := bad
  exact ⟨l,produced,assigned l produced,operation,scope l produced,(m.protectedWindow u,p),
    fun same => prohibited _ p outside untrusted critical (same.mp (effective l p opener write))⟩

theorem independent_assignment {R C : Type} (a : PrivilegeAssignment String R C)
    (absent : ∀ s, ¬ a.occurred s) : WebLinkToUntrustedTargetWithOpenerAccess permitted.model () ∧
    ∀ s, ¬ IncorrectPrivilegeAssignment a s :=
  ⟨by decide,fun s h => absent s h.1⟩

end CWE.WebLinkOpener
