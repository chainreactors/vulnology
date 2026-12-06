import Vulnology.CWE.BehaviorOrder
import Vulnology.Theories.ObservedBehavior
import Vulnology.CWE.CWE691ControlFlowManagement

namespace CWE.ProductBehaviorOrder

def pathOrder [DecidableEq O] (path : List O) (first second : O) : Prop :=
  first ∈ path ∧ second ∈ path ∧ path.idxOf first < path.idxOf second

def observedOrder [DecidableEq O] (m : ProductBehaviorOrder X O B) (x : X) (path : List O) :
    ControlFlow.Model Unit X Unit O :=
  SpecifiedBehavior.observed x () path (fun locations => m.correctOrder x (pathOrder locations))

theorem incorrect_order_on_observed_path {X O B : Type} [DecidableEq O] {m : ProductBehaviorOrder X O B}
    (trace : X → List O)
    (records : ∀ x a b u v, m.inScope x → m.feasible x → m.performed x a u → m.performed x b v →
      (pathOrder (trace x) a b ↔ (m.order x).before a b))
    (dependsOnPerformed : ∀ x left right, (∀ a b u v, m.performed x a u → m.performed x b v →
      (left a b ↔ right a b)) → m.correctOrder x left → m.correctOrder x right)
    (incorrect : IncorrectBehaviorOrder m) :
    ∃ x, m.inScope x ∧ m.feasible x ∧ InsufficientControlFlowManagement (m.observedOrder x (trace x)) () := by
  obtain ⟨x, _, _, _, _, scope, feasible, _, _, _, _, wrong⟩ := incorrect
  refine ⟨x, scope, feasible, (SpecifiedBehavior.observed_violation_iff _ _ _ _).mpr ?_⟩
  exact fun permitted => wrong (dependsOnPerformed x _ _
    (fun a b u v => records x a b u v scope feasible) permitted)

end CWE.ProductBehaviorOrder
