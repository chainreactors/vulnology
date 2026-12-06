import Vulnology.CWE.PrivilegeHandlingExceptional

namespace VulnologyTests.Proofs.PrivilegeHandlingExceptional

theorem case_274_to_755_refinement : (
open CWE in ∀ {Site : Type} {Privilege : Type}
  {Response : Type} {m : PrivilegeOperationHandling Site Privilege Response} {site : Site}
  {unusual : Site → Prop},
  ImproperInsufficientPrivilegeHandling m site →
    unusual site → ImproperExceptionalConditionHandling (m.asExceptionalHandling unusual) site
) :=
@CWE.insufficientPrivilegeHandling_with_unusual_implies_exceptionalFailure

theorem case_280_to_755_permission_denial_under_exception_contract : (
open CWE in
∀ {S R A P E : Type} {m : PermissionOperationHandling S R A P E} {site : S} {unusual : S → Prop},
  ImproperInsufficientPermissionHandling m site → unusual site →
  ImproperExceptionalConditionHandling (m.asPrivilegeHandling.asExceptionalHandling unusual) site
) :=
by
  intro S R A P E m site unusual denied exceptional
  exact CWE.insufficientPrivilegeHandling_with_unusual_implies_exceptionalFailure denied exceptional

end VulnologyTests.Proofs.PrivilegeHandlingExceptional
