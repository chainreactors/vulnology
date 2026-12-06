import Vulnology.Mod.PrivilegeReductionBoundary

namespace VulnologyTests.Proofs.PrivilegeReductionBoundary

theorem case_272_to_271_same_continuation_transfers_control : (
open CWE in ∀ {E O P A R : Type} (ordinary : PrivilegedOperationExit E O P) (handoff : PrivilegedResourceHandoff E A R P)
    (e : E), ordinary.boundary = handoff.boundary → handoff.transferred e →
  (∀ p, handoff.recipientAuthority e (handoff.recipient e) p → ordinary.invokingAuthority e p) →
  (∀ p, ordinary.boundary.retained e p → ordinary.requiredForOperation e (ordinary.operation e) p → handoff.carried e (handoff.target e) p) →
  LeastPrivilegeViolation ordinary e → PrivilegeDropBeforeHandoffFailure handoff e
) :=
open CWE in fun ordinary handoff e same transferred approved carried ⟨scope, reached, _, p, residual, needed, outside⟩ =>
  ⟨same ▸ scope, same ▸ reached, transferred, p, same ▸ residual, fun allowed => outside (approved p allowed),
    carried p residual.2.2 needed⟩

end VulnologyTests.Proofs.PrivilegeReductionBoundary
