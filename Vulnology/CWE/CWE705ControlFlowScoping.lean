import Vulnology.Theories.ObservedBehavior

namespace CWE.ControlResume

/-- The event after which control should resume. A detected condition carries
its identity so policies may distinguish conditions within the same task. -/
inductive Trigger (Condition : Type u) where
  | completed
  | detected (condition : Condition)
  deriving DecidableEq

abbrev Model (Run Task Condition Location : Type) :=
  SpecifiedBehavior.Model Run Task (Trigger Condition) (Option Location)

end CWE.ControlResume

namespace CWE

/-- A completed task or detected condition has an observed continuation that
violates the applicable location policy. A known stop is represented by an
observed `none`; lack of an observation does not establish a stop. -/
def IncorrectControlFlowScoping {Run Task Condition Location : Type} (m : ControlResume.Model Run Task Condition Location) (run : Run) : Prop :=
  SpecifiedBehavior.Violation m run

namespace ControlResume

structure Observation (Task Condition Location : Type) where
  task : Task
  trigger : Trigger Condition
  destination : Option Location
  permitted : Option Location → Prop

def Observation.model (o : Observation T C L) : Model Unit T C L :=
  SpecifiedBehavior.observed o.task o.trigger o.destination o.permitted

theorem Observation.incorrect_iff (o : Observation T C L) :
    IncorrectControlFlowScoping o.model () ↔ ¬ o.permitted o.destination :=
  SpecifiedBehavior.observed_violation_iff _ _ _ _

end ControlResume
end CWE
