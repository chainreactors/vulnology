import Vulnology.CWE.ControlFlowImplementation
import Vulnology.CWE.CWE691ControlFlowManagement

namespace CWE.ControlFlowImplementation

def observedPaths (m : ControlFlowImplementation R B (List L))
    (specified : R → Prop) (permits : R → List L → Prop) : ControlFlow.Model Unit Unit R L where
  inScope _ := True
  specified _ _ request := m.calculation.inScope request ∧ specified request
  performs _ _ request path := ∃ behavior, m.calculation.produced request behavior ∧ m.follows request behavior path
  conforms _ _ request path := permits request path

theorem incorrect_path_violates_specification {m : ControlFlowImplementation R B (List L)}
    {specified : R → Prop} {permits : R → List L → Prop}
    (covered : ∀ request, m.calculation.inScope request → specified request)
    (sufficient : ∀ request behavior path, m.calculation.inScope request → m.calculation.produced request behavior →
      m.follows request behavior path → permits request path → m.calculation.correct request behavior)
    (incorrect : AlwaysIncorrectControlFlowImplementation m) :
    InsufficientControlFlowManagement (m.observedPaths specified permits) () := by
  obtain ⟨path, ⟨request, behavior, scope, produced, followed⟩, wrong⟩ := incorrect
  exact ⟨trivial, (), request, path, ⟨scope, covered request scope⟩, ⟨behavior, produced, followed⟩,
    fun allowed => wrong request behavior scope produced followed (sufficient request behavior path scope produced followed allowed)⟩

end CWE.ControlFlowImplementation
