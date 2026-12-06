import Vulnology.Mod.PrivilegeReductionBoundary
import Vulnology.CWE.AccessControl

namespace VulnologyTests.Proofs.PrivilegeReductionBoundary__AccessControl

theorem case_271_to_269_recipient_control_after_handoff : (
open CWE in ∀ {E A R P C : Type} (handoff : PrivilegedResourceHandoff E A R P) (management : PrivilegeManagement A P C)
    (e : E) (capability : R → P → C),
  (handoff.transferred e → management.inScope (handoff.recipient e)) →
  (∀ p, handoff.boundary.retained e p → handoff.carried e (handoff.target e) p →
    management.sphere management.actual (handoff.recipient e) (capability (handoff.target e) p)) →
  (∀ p, management.sphere management.expected (handoff.recipient e) (capability (handoff.target e) p) →
    handoff.recipientAuthority e (handoff.recipient e) p) →
  PrivilegeDropBeforeHandoffFailure handoff e → ImproperPrivilegeManagement management (handoff.recipient e)
) :=
open CWE in fun handoff management e capability applicable actual approved ⟨_, _, transferred, p, residual, prohibited, carried⟩ =>
  excessPrivilege_implies_improperPrivilegeManagement (applicable transferred) (actual p residual.2.2 carried)
    (fun allowed => prohibited (approved p allowed))

end VulnologyTests.Proofs.PrivilegeReductionBoundary__AccessControl
