import Vulnology.CWE.DoubleCheckedLocking

namespace VulnologyTests.Proofs.DoubleCheckedLocking

theorem case_609_coordinated : (
open CWE in ∀ {R L S E A : Type} (plan : InitializationPlan R L) (p : SynchronizationProtocol S E R A) initial r, p.AllSchedulesCoordinated initial r → ¬ DoubleCheckedLocking plan p initial r
) :=
@CWE.InitializationPlan.coordination_excludes

theorem case_609_outer_test_under_lock : (
open CWE in ∀ {L R S E A : Type} (l : L) (body : InitializationPlan R L) (p : SynchronizationProtocol S E R A) initial r, ¬ DoubleCheckedLocking (.hold l body) p initial r
) :=
@CWE.InitializationPlan.guarded_outer_test

end VulnologyTests.Proofs.DoubleCheckedLocking
