import VulnologyExamples.BehaviorOrderExamples
import Vulnology.Theories.ObservedBehavior
import Vulnology.CWE.CWE691ControlFlowManagement

namespace VulnologyTests.Proofs.BehaviorOrderExamples__ObservedBehavior__CWE691ControlFlowManagement

theorem case_696_effect_before_inspection_violates_a_sequenced_path : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in
  let path := (evaluate reversed request).state.trace.map Event.behavior
  IncorrectBehaviorOrder (model reversed) ∧ InsufficientControlFlowManagement
    (SpecifiedBehavior.observed request () path (fun p => p = [.inspect, .effect])) ()
) :=
open CWE.BehaviorOrderExamples in by
  refine ⟨reversed_is_696, (SpecifiedBehavior.observed_violation_iff _ _ _ _).mpr ?_⟩
  decide

theorem case_696_product_order_failure_with_both_site_orders_permitted : (
open CWE CWE.BehaviorOrderRuntime CWE.BehaviorOrderExamples in
  let path := (evaluate reversed request).state.trace.map Event.behavior
  IncorrectBehaviorOrder (model reversed) ∧ ¬ InsufficientControlFlowManagement
    (SpecifiedBehavior.observed request () path (fun p => p = [.inspect, .effect] ∨ p = [.effect, .inspect])) ()
) :=
open CWE.BehaviorOrderExamples in by
  exact ⟨reversed_is_696, fun failure => (SpecifiedBehavior.observed_violation_iff _ _ _ _).mp failure (Or.inr rfl)⟩

end VulnologyTests.Proofs.BehaviorOrderExamples__ObservedBehavior__CWE691ControlFlowManagement
