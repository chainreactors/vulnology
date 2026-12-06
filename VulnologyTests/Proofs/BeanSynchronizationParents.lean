import Vulnology.CWE.BeanSynchronizationParents

namespace VulnologyTests.Proofs.BeanSynchronizationParents

theorem case_574_to_695 : (
open CWE CWE.BeanSynchronization in ∀ {S T I : Type} [DecidableEq I] [DecidableEq T] {e : Observation S T I} {spec : CodeUseSpecification.Model Unit S T}, EJBUseOfSynchronizationPrimitives e spec → e.use ∈ spec.uses → UseOfLowLevelFunctionality spec e.coordinationAt
) :=
by intro S T I di dt e spec bad entered; exact CWE.BeanSynchronization.to_695 bad entered

theorem case_574_to_821 : (
open CWE CWE.BeanSynchronization in ∀ {S T I State Event Resource Actor : Type} [DecidableEq I] [DecidableEq T] {e : Observation S T I} {spec : CodeUseSpecification.Model Unit S T} {p : SynchronizationProtocol State Event Resource Actor} {initial resource} {atSite : State → ProhibitedCode.Use Unit S T → Resource → Actor → Prop}, EJBUseOfSynchronizationPrimitives e spec → (p.inScope resource ∧ p.shared resource ∧ p.requiresCoordination resource) → (∃ trace final actor, TransitionSystem.Runs p.step initial trace final ∧ atSite final e.use resource actor ∧ p.used final resource actor ∧ p.attempted final resource actor) → ¬ p.AllSchedulesCoordinated initial resource → IncorrectSynchronization (e.protocol resource atSite p) initial
) :=
by intro S T I State Event Resource Actor di dt e spec p initial resource atSite bad scope observed fails; exact CWE.BeanSynchronization.to_821 bad scope observed fails

end VulnologyTests.Proofs.BeanSynchronizationParents
