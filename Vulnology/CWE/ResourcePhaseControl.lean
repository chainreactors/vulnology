import Vulnology.CWE.CWE666ResourcePhase
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.ResourcePhasePolicy

variable {Resource Moment Operation Phase Event : Type}

def protocol (p : ResourcePhasePolicy Resource Moment Operation Phase) (step : Moment → Event → Moment → Prop) :
    ResourceProtocol Moment Event Resource where
  step := step
  inScope t r := p.inScope r t
  controlled t r := ∀ op, p.performed r t op → p.permits r op (p.phaseAt r t)

theorem resourceControl_iff_reachable_wrongPhase (p : ResourcePhasePolicy Resource Moment Operation Phase)
    (step : Moment → Event → Moment → Prop) (initial : Moment) :
    ImproperResourceControl (p.protocol step) initial ↔
      ∃ trace t, TransitionSystem.Runs step initial trace t ∧ ∃ r, OperationInWrongPhase p r t := by
  simp only [ImproperResourceControl, TransitionSystem.Vulnerable, ResourceProtocol.Safe, protocol,
    OperationInWrongPhase, Classical.not_forall, exists_prop]

end CWE.ResourcePhasePolicy
