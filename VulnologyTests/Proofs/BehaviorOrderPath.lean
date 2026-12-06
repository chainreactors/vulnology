import Vulnology.CWE.BehaviorOrderPath

namespace VulnologyTests.Proofs.BehaviorOrderPath

theorem case_696_to_691_order_of_performed_occurrences_in_the_control_trace : (
open CWE CWE.ProductBehaviorOrder in ∀ {X O B : Type} [DecidableEq O] {m : ProductBehaviorOrder X O B} (trace : X → List O),
  (∀ x a b u v, m.inScope x → m.feasible x → m.performed x a u → m.performed x b v →
    (pathOrder (trace x) a b ↔ (m.order x).before a b)) →
  (∀ x left right, (∀ a b u v, m.performed x a u → m.performed x b v → (left a b ↔ right a b)) →
    m.correctOrder x left → m.correctOrder x right) →
  IncorrectBehaviorOrder m → ∃ x, m.inScope x ∧ m.feasible x ∧ InsufficientControlFlowManagement (m.observedOrder x (trace x)) ()
) :=
@CWE.ProductBehaviorOrder.incorrect_order_on_observed_path

end VulnologyTests.Proofs.BehaviorOrderPath
