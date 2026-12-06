import Vulnology.CWE.CWE666ResourcePhase
import Vulnology.CWE.CWE672OperationAfterRelease

namespace CWE

variable {Resource : Type u} {Moment : Type v}

def ResourceHistory.operationPhase (h : ResourceHistory Resource Moment) : ResourcePhasePolicy Resource Moment Unit Prop :=
  .single h.inScope h.operates (fun r t => ∃ prior, h.before prior t ∧ h.Invalidated r prior)

theorem operationAfterRelease_iff_wrongInvalidationPhase (h : ResourceHistory Resource Moment) (r : Resource) (t : Moment) :
    OperationAfterRelease h r t ↔ OperationInWrongPhase h.operationPhase r t :=
  (ResourcePhasePolicy.single_wrongPhase_iff h.inScope h.operates
    (fun r t => ∃ prior, h.before prior t ∧ h.Invalidated r prior) r t).symm

end CWE
