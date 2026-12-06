import Vulnology.CWE.ResourcePhaseControl

namespace VulnologyTests.Proofs.ResourcePhaseControl

theorem case_666_to_664_refinement : (
open CWE in ∀ {Resource Moment Operation Phase Event : Type}
  (p : ResourcePhasePolicy Resource Moment Operation Phase) (step : Moment → Event → Moment → Prop)
  (initial : Moment),
  ImproperResourceControl (p.protocol step) initial ↔
    ∃ trace t, TransitionSystem.Runs step initial trace t ∧ ∃ r, OperationInWrongPhase p r t
) :=
@CWE.ResourcePhasePolicy.resourceControl_iff_reachable_wrongPhase

end VulnologyTests.Proofs.ResourcePhaseControl
