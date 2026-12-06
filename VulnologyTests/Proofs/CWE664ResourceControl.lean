import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.CWE664ResourceControl

theorem resource_lifecycle_scope_boundary : (
open CWE in ∀ {S E R : Type} (p : ResourceProtocol S E R) (initial : S),
    (∀ state resource, p.inScope state resource → p.controlled state resource) →
    ¬ ImproperResourceControl p initial
) :=
open CWE in fun p initial approved => resourceInvariant_excludes_improperResourceControl p (approved initial) (fun _ _ next _ _ => approved next)

end VulnologyTests.Proofs.CWE664ResourceControl
