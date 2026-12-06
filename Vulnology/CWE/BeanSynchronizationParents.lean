import Vulnology.CWE.BeanSynchronization
import Vulnology.CWE.SynchronizationModel

namespace CWE.BeanSynchronization

variable {S T I State Event Resource Actor : Type} [DecidableEq I] [DecidableEq T]

theorem to_695 {e : Observation S T I} {spec : CodeUseSpecification.Model Unit S T}
    (bad : EJBUseOfSynchronizationPrimitives e spec) (entered : e.use ∈ spec.uses) :
    UseOfLowLevelFunctionality spec e.coordinationAt := EnterpriseBean.to_695 bad entered

/-- Restrict use attribution to this primitive and to its reviewed resource.
All schedules, including their coordination conditions, belong to the original deployment. -/
def Observation.protocol (e : Observation S T I) (resource : Resource)
    (atSite : State → ProhibitedCode.Use Unit S T → Resource → Actor → Prop)
    (p : SynchronizationProtocol State Event Resource Actor) : SynchronizationProtocol State Event Resource Actor :=
  {p with used := fun state r actor => r = resource ∧ e.coordinationAt e.use ∧ atSite state e.use r actor ∧ p.used state r actor}

theorem to_821 {e : Observation S T I} {spec : CodeUseSpecification.Model Unit S T}
    {p : SynchronizationProtocol State Event Resource Actor} {initial resource}
    {atSite : State → ProhibitedCode.Use Unit S T → Resource → Actor → Prop}
    (bad : EJBUseOfSynchronizationPrimitives e spec)
    (scope : p.inScope resource ∧ p.shared resource ∧ p.requiresCoordination resource)
    (observed : ∃ trace final actor, TransitionSystem.Runs p.step initial trace final ∧
      atSite final e.use resource actor ∧ p.used final resource actor ∧ p.attempted final resource actor)
    (fails : ¬ p.AllSchedulesCoordinated initial resource) :
    IncorrectSynchronization (e.protocol resource atSite p) initial := by
  obtain ⟨trace,final,actor,run,here,used,attempt⟩ := observed
  exact ⟨trace,final,run,resource,actor,scope.1,scope.2.1,scope.2.2,⟨rfl,bad.2.2.2.1,here,used⟩,attempt,fails⟩

end CWE.BeanSynchronization
