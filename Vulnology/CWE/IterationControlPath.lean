import Vulnology.CWE.IterationLimitsModel
import Vulnology.CWE.CWE691ControlFlowManagement
import Vulnology.CWE.CountedPathEntries

namespace CWE.IterationLimit

def observedPaths (m : IterationLimit C S E) (steps : E → List L)
    (specified : C → Prop) (permits : C → List L → Prop) : ControlFlow.Model C Unit Unit L where
  inScope := m.inScope
  specified c _ _ := specified c
  performs c _ _ path := ∃ events final, TransitionSystem.Runs (m.step c) (m.initial c) events final ∧
    path = events.flatMap steps
  conforms c _ _ path := permits c path

theorem excess_visits_controlled_entry [DecidableEq L] {m : IterationLimit C S E} {context}
    (steps : E → List L) (entry : L) {specified : C → Prop} {permits : C → List L → Prop}
    (applies : specified context) (enters : ∀ event, m.counted event = true → entry ∈ steps event)
    (bound : ∀ path, permits context path → path.count entry ≤ m.allowance context)
    (excess : ExcessiveIteration m context) :
    InsufficientControlFlowManagement (m.observedPaths steps specified permits) context := by
  obtain ⟨scope, events, final, actual, over⟩ := excess
  have lower := counted_entries_le_path events m.counted steps entry (fun event _ => enters event)
  exact ⟨scope, (), (), events.flatMap steps, applies, ⟨events, final, actual, rfl⟩,
    fun permitted => (Nat.not_lt_of_ge (Nat.le_trans lower (bound _ permitted))) over⟩

end CWE.IterationLimit
