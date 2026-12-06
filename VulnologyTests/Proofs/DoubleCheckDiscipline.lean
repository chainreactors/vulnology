import Vulnology.Mod.DoubleCheckDiscipline

namespace VulnologyTests.Proofs.DoubleCheckDiscipline

theorem case_609_permitted_unready_use : (
open CWE in DoubleCheckedLocking (.doubleCheck () ()) InitializationPlan.visibilityProtocol .empty ()
) :=
CWE.InitializationPlan.observed_insufficient

theorem case_609_same_lock_contract : (
open CWE in ∀ {R L S E A : Type} (plan : InitializationPlan R L) (p : SynchronizationProtocol S E R A) (q : LockingDiscipline S E L A) initial r, (∀ s e t, p.step s e t → q.step s e t) → (∀ lock final actor, plan = .doubleCheck r lock → p.used final r actor → ¬ p.coordinated final r → q.inScope lock ∧ q.involved final lock actor ∧ ¬ q.controlled final lock actor ∧ q.unexpected final lock actor) → DoubleCheckedLocking plan p initial r → ImproperLocking q initial
) :=
by intros; apply CWE.InitializationPlan.to_lock_discipline <;> assumption

theorem case_609_independent_lock_contract : (
open CWE in DoubleCheckedLocking (.doubleCheck () ()) InitializationPlan.visibilityProtocol .empty () ∧ ¬ ImproperLocking InitializationPlan.independentDiscipline .empty
) :=
CWE.InitializationPlan.independent_discipline_boundary

end VulnologyTests.Proofs.DoubleCheckDiscipline
