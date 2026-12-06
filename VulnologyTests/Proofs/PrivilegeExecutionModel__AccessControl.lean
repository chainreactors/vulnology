import Vulnology.CWE.PrivilegeExecutionModel
import Vulnology.CWE.AccessControl

namespace VulnologyTests.Proofs.PrivilegeExecutionModel__AccessControl

theorem case_250_to_269_excess_operative_capability : (
open CWE in ∀ {E P T A C : Type} (exec : PrivilegeExecution E P T) (management : PrivilegeManagement A P C)
    (event : E) (actor : A) (capability : P → C),
  (exec.inScope event → management.inScope actor) →
  (∀ p, exec.actual event p → management.sphere management.actual actor (capability p)) →
  (∀ minimum, exec.MinimalSufficient event minimum → ∀ p, management.sphere management.expected actor (capability p) → minimum p) →
  ExecutionWithUnnecessaryPrivileges exec event → ImproperPrivilegeManagement management actor
) :=
open CWE in fun exec management event actor capability applicable actual intended
    ⟨scope, _, minimum, sufficient, ⟨_, p, held, extra⟩, _⟩ =>
  excessPrivilege_implies_improperPrivilegeManagement (applicable scope) (actual p held)
    (fun allowed => extra (intended minimum sufficient p allowed))

end VulnologyTests.Proofs.PrivilegeExecutionModel__AccessControl
