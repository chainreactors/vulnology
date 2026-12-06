import Vulnology.CWE.IndexableResourceControl

namespace VulnologyTests.Proofs.IndexableResourceControl

theorem case_118_to_664_refinement : (
open CWE in ∀
  {State Event Resource Operation Position : Type} (m : IndexableResource State Resource Operation Position)
  (step : State → Event → State → Prop) (initial : State),
  ImproperResourceControl (m.protocol step) initial ↔
    ∃ history state, TransitionSystem.Runs step initial history state ∧ IncorrectAccessOfIndexableResource m state
) :=
@CWE.IndexableResource.resourceControl_iff_reachable_indexableAccess

end VulnologyTests.Proofs.IndexableResourceControl
