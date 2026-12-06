import Vulnology.CWE.ResourceAllocationModel
import Vulnology.CWE.CWE664ResourceControl

namespace VulnologyTests.Proofs.ResourceAllocationModel__CWE664ResourceControl

theorem case_410_to_664_lifecycle_control : (
open CWE in ∀ {S R E : Type} (m : PeakCapacity R S) (p : ResourceProtocol S E R) (initial : S),
    InsufficientResourcePool m →
    (∀ s, m.approved s → m.legitimate s → m.jointlyFeasible s → ∃ trace, TransitionSystem.Runs p.step initial trace s) →
    (∀ s r, m.approved s → m.limited r → p.inScope s r) →
    (∀ s r, m.legitimate s → m.jointlyFeasible s → p.controlled s r → m.simultaneousDemand s r ≤ m.capacity r) →
    ImproperResourceControl p initial
) :=
open CWE in fun m p initial ⟨r,s,limited,approved,legitimate,feasible,excess⟩ registered scope capacity =>
    p.loss_at (registered s approved legitimate feasible) (scope s r approved limited)
      (fun controlled => (Nat.not_lt_of_ge (capacity s r legitimate feasible controlled)) excess)

end VulnologyTests.Proofs.ResourceAllocationModel__CWE664ResourceControl
