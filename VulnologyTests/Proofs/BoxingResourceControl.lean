import Vulnology.CWE.BoxingResourceControl

namespace VulnologyTests.Proofs.BoxingResourceControl

theorem case_1235_observed_charge_with_independent_control_failure : (
open CWE CWE.Boxing in ∀ {O S E R : Type} (m : BoxedOperation O (Charge S E R)) (c : LimitedResourceControl S E R) (a : O), (∀ w, m.feasible w a → TransitionSystem.Runs c.protocol.step c.initial w.history w.before ∧ c.protocol.step w.before w.event w.after ∧ (c.allocation w.before w.event w.after w.resource ∨ c.maintenance w.before w.event w.after w.resource)) → (∀ w b, m.Saving w a b → c.limited w.resource ∧ c.protocol.inScope w.after w.resource ∧ ¬ c.protocol.controlled w.after w.resource) → IncorrectUseOfBoxingForPerformanceCriticalOperations m a → ImproperLimitedResourceControl c
) :=
@CWE.Boxing.observed_uncontrolled_charge

theorem case_1235_saving_with_controlled_charge : (
open CWE CWE.Boxing in (Comparison.mk true true 2 0).meaning ∧ ¬ ImproperLimitedResourceControl controlledCharge
) :=
CWE.Boxing.saving_with_control

end VulnologyTests.Proofs.BoxingResourceControl
