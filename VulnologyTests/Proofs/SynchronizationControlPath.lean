import Vulnology.CWE.SynchronizationControlPath

namespace VulnologyTests.Proofs.SynchronizationControlPath

theorem case_662_to_691_control_path_contract_protects_required_exclusivity : (
open CWE in ∀ {M E R A L : Type} (p : SynchronizationProtocol M E R A) initial
  (observe : List E → M → Option (List L)) (permits : M → List L → Prop),
  ImproperSynchronization p initial →
  (∀ events final, TransitionSystem.Runs p.step initial events final → ¬ p.Safe final → ∃ path, observe events final = some path) →
  (∀ events final path, TransitionSystem.Runs p.step initial events final → observe events final = some path → permits initial path → p.Safe final) →
  InsufficientControlFlowManagement (p.controlPaths observe permits) initial
) :=
open CWE in fun _ _ _ _ => SynchronizationProtocol.unsafeSynchronization_implies_pathViolation

end VulnologyTests.Proofs.SynchronizationControlPath
