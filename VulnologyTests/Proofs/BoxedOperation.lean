import Vulnology.CWE.BoxedOperation

namespace VulnologyTests.Proofs.BoxedOperation

theorem case_1235_no_avoidable_representation_cost : (
open CWE in ∀ {O W : Type} (m : BoxedOperation O W) (a : O), (∀ w b, m.feasible w a → m.alternative w a b → m.cost w a ≤ m.cost w b) → ¬ IncorrectUseOfBoxingForPerformanceCriticalOperations m a
) :=
@CWE.no_boxing_saving

end VulnologyTests.Proofs.BoxedOperation
