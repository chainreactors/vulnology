import Vulnology.Mod.ReferenceResolution
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.ReferenceResolution__CWE664ResourceControl

theorem case_706_to_664_lifecycle_control : (
open CWE in ∀ {S N R Event : Type} (m : ReferenceResolution S N R) (p : ResourceProtocol S Event R)
    (initial state : S),
    (∃ trace, TransitionSystem.Runs p.step initial trace state) → IncorrectlyResolvedReference m state →
    (∀ name r, m.supplied state name → m.resolves state name r → m.uses state name r → p.inScope state r) →
    (∀ name r, m.resolves state name r → m.uses state name r → p.controlled state r → m.intended state r) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial state reached wrong => by
  intro scope contract
  obtain ⟨_,name,r,supplied,resolved,used,unintended⟩ := wrong
  exact p.loss_at reached (scope name r supplied resolved used) (fun controlled => unintended (contract name r resolved used controlled))

end VulnologyTests.Proofs.ReferenceResolution__CWE664ResourceControl
