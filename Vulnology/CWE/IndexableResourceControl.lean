import Vulnology.CWE.CWE118IndexableResource
import Vulnology.CWE.CWE664ResourceControl

namespace CWE.IndexableResource

variable {State Event Resource Operation Position : Type}

/-- The CWE-664 control invariant specializes to containment of every effective
indexed operation. The caller supplies the actual transition relation. -/
def protocol (m : IndexableResource State Resource Operation Position) (step : State → Event → State → Prop) :
    ResourceProtocol State Event Resource where
  step := step
  inScope := m.inScope
  controlled state resource := ∀ operation position,
    m.effective state resource operation position → m.within state resource operation position

theorem resourceControl_iff_reachable_indexableAccess (m : IndexableResource State Resource Operation Position)
    (step : State → Event → State → Prop) (initial : State) :
    ImproperResourceControl (m.protocol step) initial ↔
      ∃ history state, TransitionSystem.Runs step initial history state ∧ IncorrectAccessOfIndexableResource m state := by
  constructor
  · rintro ⟨history, state, run, broken⟩
    refine ⟨history, state, run, ?_⟩
    apply Classical.byContradiction
    intro safe
    exact broken (fun resource scope operation position access =>
      (indexableAccess_safe_iff m state).mp safe resource operation position scope access)
  · rintro ⟨history, state, run, resource, operation, position, scope, access, outside⟩
    exact ⟨history, state, run, fun safe => outside (safe resource scope operation position access)⟩

end CWE.IndexableResource
