import Vulnology.CWE.ResourcePhaseInvalidation

namespace VulnologyTests.Proofs.ResourcePhaseInvalidation

theorem case_672_to_666_refinement : (
open CWE in ∀ {Resource : Type} {Moment : Type}
  (h : ResourceHistory Resource Moment) (r : Resource) (t : Moment),
  OperationAfterRelease h r t ↔ OperationInWrongPhase h.operationPhase r t
) :=
@CWE.operationAfterRelease_iff_wrongInvalidationPhase

end VulnologyTests.Proofs.ResourcePhaseInvalidation
