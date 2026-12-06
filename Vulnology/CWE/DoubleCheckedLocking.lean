import Vulnology.CWE.SynchronizationModel

namespace CWE

/-- The access protocol projected onto readiness tests, explicit locks and
the selected resource. The two branches of a test are ready and absent. -/
inductive InitializationPlan (Resource Lock : Type) where
  | use (resource : Resource)
  | initializeAndUse (resource : Resource)
  | test (resource : Resource) (ready absent : InitializationPlan Resource Lock)
  | hold (lock : Lock) (body : InitializationPlan Resource Lock)
  deriving DecidableEq

def InitializationPlan.doubleCheck (r : R) (l : L) : InitializationPlan R L :=
  .test r (.use r) (.hold l (.test r (.use r) (.initializeAndUse r)))

/-- CWE-609. At least one execution admitted by the language and resource
environment permits a use without the synchronization that resource requires. -/
def DoubleCheckedLocking (plan : InitializationPlan R L) (p : SynchronizationProtocol S E R A)
    (initial : S) (r : R) : Prop :=
  (∃ l, plan = .doubleCheck r l) ∧ p.inScope r ∧ p.shared r ∧ p.requiresCoordination r ∧
  ∃ events final, TransitionSystem.Runs p.step initial events final ∧
    (∃ actor, p.used final r actor) ∧ ¬ p.coordinated final r

theorem InitializationPlan.coordination_excludes (plan : InitializationPlan R L)
    (p : SynchronizationProtocol S E R A) (initial : S) (r : R)
    (safe : p.AllSchedulesCoordinated initial r) : ¬ DoubleCheckedLocking plan p initial r := by
  rintro ⟨_, _, _, _, events, final, run, _, missing⟩
  exact missing (safe events final run)

theorem InitializationPlan.guarded_outer_test (l : L) (body : InitializationPlan R L)
    (p : SynchronizationProtocol S E R A) (initial : S) (r : R) :
    ¬ DoubleCheckedLocking (.hold l body) p initial r := by
  rintro ⟨⟨_, shape⟩, _⟩
  cases shape

end CWE
