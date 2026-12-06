import Vulnology.Theories.EventOrder

/-! Product-performed behaviors and actor-enforced workflows are different.
The complete approved order contract need not impose a total order, and is
independent of the implementation's actual order. Actual related occurrences
must be present; an omitted behavior alone does not establish wrong order. -/
namespace CWE

structure ProductBehaviorOrder (Execution : Type u) (Occurrence : Type v) (Behavior : Type w) where
  inScope : Execution → Prop
  feasible : Execution → Prop
  performed : Execution → Occurrence → Behavior → Prop
  related : Execution → Occurrence → Occurrence → Prop
  order : Execution → EventOrder.Strict Occurrence
  correctOrder : Execution → (Occurrence → Occurrence → Prop) → Prop

/-- CWE-696: multiple actual related product behaviors violate the independently
approved order. No realized downstream weakness or attacker premise is added. -/
def IncorrectBehaviorOrder (m : ProductBehaviorOrder Execution Occurrence Behavior) : Prop :=
  ∃ execution first second firstBehavior secondBehavior,
    m.inScope execution ∧ m.feasible execution ∧ first ≠ second ∧
    m.performed execution first firstBehavior ∧ m.performed execution second secondBehavior ∧
    m.related execution first second ∧ ¬ m.correctOrder execution (m.order execution).before

theorem correct_product_order_excludes_incorrectBehaviorOrder
    {m : ProductBehaviorOrder Execution Occurrence Behavior}
    (correct : ∀ execution, m.inScope execution → m.feasible execution →
      m.correctOrder execution (m.order execution).before) : ¬ IncorrectBehaviorOrder m := by
  rintro ⟨execution, _, _, _, _, scope, feasible, _, _, _, _, wrong⟩
  exact wrong (correct execution scope feasible)

end CWE
