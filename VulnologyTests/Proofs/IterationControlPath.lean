import Vulnology.CWE.IterationControlPath

namespace VulnologyTests.Proofs.IterationControlPath

theorem case_834_to_691_counted_iterations_visit_the_controlled_entry : (
open CWE in ∀ {L C S E : Type} [DecidableEq L] {m : IterationLimit C S E} {context}
    (steps : E → List L) (entry : L) {specified : C → Prop} {permits : C → List L → Prop},
  specified context → (∀ event, m.counted event = true → entry ∈ steps event) →
  (∀ path, permits context path → path.count entry ≤ m.allowance context) →
  ExcessiveIteration m context → InsufficientControlFlowManagement (m.observedPaths steps specified permits) context
) :=
@CWE.IterationLimit.excess_visits_controlled_entry

end VulnologyTests.Proofs.IterationControlPath
