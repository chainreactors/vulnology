import Vulnology.CWE.WebLinkOpenerAssignment

namespace VulnologyTests.Proofs.WebLinkOpenerAssignment

theorem web_link_opener_to_266 : (
open CWE CWE.WebLinkOpener in ∀ {U L S W P Right : Type} {m : Model U L S W P} {u : U} (bad : WebLinkToUntrustedTargetWithOpenerAccess m u)
    (a : PrivilegeAssignment S Right (W × P))
    (assigned : ∀ l, m.produced u l → a.occurred (m.target l))
    (operation : a.management.operation = .assign)
    (scope : ∀ l, m.produced u l → a.management.inScope (m.target l))
    (effective : ∀ l p, m.opener u l (m.target l) (m.protectedWindow u) →
      m.writable u (m.target l) (m.protectedWindow u) p = some true →
      a.management.sphere a.management.actual (m.target l) (m.protectedWindow u,p))
    (prohibited : ∀ s p, m.controlled u s = some false → m.trusted u s = some false →
      m.critical u (m.protectedWindow u) p → ¬ a.management.sphere a.management.expected s (m.protectedWindow u,p)), ∃ l, m.produced u l ∧ IncorrectPrivilegeAssignment a (m.target l)
) :=
@CWE.WebLinkOpener.to_266

theorem web_link_opener_independent_assignment : (
open CWE CWE.WebLinkOpener in ∀ {R C : Type} (a : PrivilegeAssignment String R C)
    (absent : ∀ s, ¬ a.occurred s), WebLinkToUntrustedTargetWithOpenerAccess permitted.model () ∧
    ∀ s, ¬ IncorrectPrivilegeAssignment a s
) :=
@CWE.WebLinkOpener.independent_assignment

end VulnologyTests.Proofs.WebLinkOpenerAssignment
