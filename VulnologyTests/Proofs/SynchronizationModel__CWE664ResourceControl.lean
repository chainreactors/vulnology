import Vulnology.CWE.SynchronizationModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.SynchronizationModel__CWE664ResourceControl

theorem case_662_to_664_lifecycle_control : (
open CWE in ∀ {S E R A : Type} (m : SynchronizationProtocol S E R A) (p : ResourceProtocol S E R) (initial : S),
    ImproperSynchronization m initial → p.step = m.step →
    (∀ s r, m.inScope r → m.shared r → m.requiresExclusive r → p.inScope s r) →
    (∀ s r, m.requiresExclusive r → p.controlled s r → m.Exclusive s r) → ImproperResourceControl p initial
) :=
open CWE in fun m p initial ⟨trace,state,run,broken⟩ same scope exclusion => by
  refine ⟨trace,state,same ▸ run,fun safe => broken ?_⟩
  exact fun r relevant shared exclusive => exclusion state r exclusive (safe r (scope state r relevant shared exclusive))

end VulnologyTests.Proofs.SynchronizationModel__CWE664ResourceControl
